-- Prove2me | solution 1 for AgnosticTNS.Supplement.theorem_6_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:46:02.503802+00:00
-- url     : https://prove2.me/submissions/f2efbbe2-1578-4720-ae2e-1defe0174b94

import Mathlib
import Definitions.hex_58.hex_23.Def_AgnosticTNS_Supplement_wP
import Definitions.hex_dc.hex_9d.Def_AgnosticTNS_Supplement_cwGraph
import Definitions.hex_45.hex_2f.Def_AgnosticTNS_Supplement_RerouteStep
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi

open Classical
set_option linter.unusedVariables false

namespace AgnosticTNS.Supplement.RR

theorem transfer {n d : ℕ} {G1 G2 : SimpleGraph (Fin n)} {w1 : G1.edgeSet → ℕ} {w2 : G2.edgeSet → ℕ}
    (φ1 : (v : Fin n) → Fin d → ((e : G1.incidenceSet v) →
      Fin (w1 ⟨e.1, G1.incidenceSet_subset v e.2⟩)) → ℂ)
    (φ2 : (v : Fin n) → Fin d → ((e : G2.incidenceSet v) →
      Fin (w2 ⟨e.1, G2.incidenceSet_subset v e.2⟩)) → ℂ)
    (Φ : ((e : G2.edgeSet) → Fin (w2 e)) → ((e : G1.edgeSet) → Fin (w1 e)))
    (Ψ : ((e : G1.edgeSet) → Fin (w1 e)) → ((e : G2.edgeSet) → Fin (w2 e)))
    (δ : ((e : G2.edgeSet) → Fin (w2 e)) → Prop)
    (h1 : ∀ J, Φ (Ψ J) = J) (h2 : ∀ J, δ (Ψ J)) (h3 : ∀ J', δ J' → Ψ (Φ J') = J')
    (hprod : ∀ (i : Fin n → Fin d) J',
      (∏ v, φ2 v (i v) (fun e => J' ⟨e.1, G2.incidenceSet_subset v e.2⟩)) =
       if δ J' then ∏ v, φ1 v (i v) (fun e => Φ J' ⟨e.1, G1.incidenceSet_subset v e.2⟩) else 0) :
    tnState G2 w2 φ2 = tnState G1 w1 φ1 := by
  funext i
  unfold tnState
  simp only [hprod]
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' Φ Ψ
  · intros; simp
  · intro J _; simp [h2]
  · intro J' hJ'; simp at hJ'; exact h3 J' hJ'
  · intro J _; exact h1 J
  · intros; rfl


/-- ℕ-value of an assignment at an unordered pair (0 off the edge set). -/
noncomputable def val {n : ℕ} {H : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ}
    (J : (e : H.edgeSet) → Fin (u e)) (f : Sym2 (Fin n)) : ℕ :=
  if h : f ∈ H.edgeSet then (J ⟨f, h⟩).val else 0

theorem val_lt_extW {n : ℕ} {H : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ}
    (J : (e : H.edgeSet) → Fin (u e)) (f : Sym2 (Fin n)) : val J f < extW H u f := by
  unfold val extW
  by_cases h : f ∈ H.edgeSet <;> simp [h]

theorem val_of_mem {n : ℕ} {H : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ}
    (J : (e : H.edgeSet) → Fin (u e)) (f : Sym2 (Fin n)) (h : f ∈ H.edgeSet) :
    val J f = (J ⟨f, h⟩).val := by
  unfold val; simp [h]

theorem extW_of_mem {n : ℕ} (H : SimpleGraph (Fin n)) (u : H.edgeSet → ℕ) (f : Sym2 (Fin n))
    (h : f ∈ H.edgeSet) : extW H u f = u ⟨f, h⟩ := by
  unfold extW; simp [h]

section reroute
variable {n : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ) (x y z : Fin n)

theorem mem_reroute (f : Sym2 (Fin n)) (hzx : z ≠ x) (hzy : z ≠ y) :
    f ∈ (rerouteGraph G x y z).edgeSet ↔
      (f ∈ G.edgeSet ∧ f ≠ s(x, y)) ∨ f = s(x, z) ∨ f = s(y, z) := by
  unfold rerouteGraph
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · rintro ⟨h1, _⟩
    rcases h1 with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨h1, h2⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      exact Or.inr h1
  · rintro (⟨h1, h2⟩ | h1 | h1)
    · exact ⟨Or.inl ⟨h1, h2⟩, G.not_isDiag_of_mem_edgeSet h1⟩
    · subst h1; refine ⟨Or.inr (by simp), ?_⟩
      simp [Sym2.mk_isDiag_iff, Ne.symm hzx]
    · subst h1; refine ⟨Or.inr (by simp), ?_⟩
      simp [Sym2.mk_isDiag_iff, Ne.symm hzy]

/-- old value of an edge from new values. -/
noncomputable def oldVal (V : Sym2 (Fin n) → ℕ) (e : Sym2 (Fin n)) : ℕ :=
  if e = s(x, y) then V s(x, z) / extW G w s(x, z)
  else if e = s(x, z) then V s(x, z) % extW G w s(x, z)
  else if e = s(y, z) then V s(y, z) % extW G w s(y, z)
  else V e

noncomputable def newVal (V : Sym2 (Fin n) → ℕ) (f : Sym2 (Fin n)) : ℕ :=
  if f = s(x, z) then V s(x, z) + extW G w s(x, z) * V s(x, y)
  else if f = s(y, z) then V s(y, z) + extW G w s(y, z) * V s(x, y)
  else V f

variable {x y z}

theorem sym_ne1 (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : s(x, y) ≠ s(x, z) := by
  intro h; rcases Sym2.eq_iff.1 h with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact hzy h.symm
  · exact hzx h1.symm
theorem sym_ne2 (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : s(x, y) ≠ s(y, z) := by
  intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hxy h1
  · exact hzx h1.symm
theorem sym_ne3 (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : s(x, z) ≠ s(y, z) := by
  intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hxy h1
  · exact hzx h1.symm

theorem rw_xz (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (h : s(x, z) ∈ (rerouteGraph G x y z).edgeSet) :
    rerouteWeight G w x y z ⟨s(x, z), h⟩ = extW G w s(x, y) * extW G w s(x, z) := by
  unfold rerouteWeight; simp

theorem rw_yz (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (h : s(y, z) ∈ (rerouteGraph G x y z).edgeSet) :
    rerouteWeight G w x y z ⟨s(y, z), h⟩ = extW G w s(x, y) * extW G w s(y, z) := by
  unfold rerouteWeight; simp [Ne.symm (sym_ne3 hxy hzx hzy)]

theorem rw_other (f : Sym2 (Fin n)) (h : f ∈ (rerouteGraph G x y z).edgeSet)
    (h1 : f ≠ s(x, z)) (h2 : f ≠ s(y, z)) :
    rerouteWeight G w x y z ⟨f, h⟩ = extW G w f := by
  unfold rerouteWeight; simp [h1, h2]


variable {G w}

theorem a_pos_of (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) :
    val J' s(x, z) < extW G w s(x, y) * extW G w s(x, z) ∧
    val J' s(y, z) < extW G w s(x, y) * extW G w s(y, z) := by
  have hm1 := (mem_reroute G x y z s(x, z) hzx hzy).2 (Or.inr (Or.inl rfl))
  have hm2 := (mem_reroute G x y z s(y, z) hzx hzy).2 (Or.inr (Or.inr rfl))
  refine ⟨?_, ?_⟩
  · rw [val_of_mem J' _ hm1, ← rw_xz G w hxy hzx hzy hm1]; exact (J' _).2
  · rw [val_of_mem J' _ hm2, ← rw_yz G w hxy hzx hzy hm2]; exact (J' _).2

theorem val_other_lt (hzx : z ≠ x) (hzy : z ≠ y)
    (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e))
    (f : Sym2 (Fin n)) (hf : f ∈ G.edgeSet) (h0 : f ≠ s(x, y)) (h1 : f ≠ s(x, z))
    (h2 : f ≠ s(y, z)) : val J' f < extW G w f := by
  have hm := (mem_reroute G x y z f hzx hzy).2 (Or.inl ⟨hf, h0⟩)
  rw [val_of_mem J' _ hm, ← rw_other G w f hm h1 h2]; exact (J' _).2

theorem oldVal_lt (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e))
    (e : G.edgeSet) : oldVal G w x y z (val J') e.1 < w e := by
  have hne := G.ne_of_adj hxy
  obtain ⟨b1, b2⟩ := a_pos_of hne hzx hzy (w := w) J'
  rw [← extW_of_mem G w e.1 e.2]
  unfold oldVal
  split_ifs with h0 h1 h2
  · rw [h0]
    have ha : 0 < extW G w s(x, z) := by
      rcases Nat.eq_zero_or_pos (extW G w s(x, z)) with h | h
      · rw [h] at b1; simp at b1
      · exact h
    rw [Nat.div_lt_iff_lt_mul ha]; exact b1
  · rw [h1]; apply Nat.mod_lt
    rcases Nat.eq_zero_or_pos (extW G w s(x, z)) with h | h
    · rw [h] at b1; simp at b1
    · exact h
  · rw [h2]; apply Nat.mod_lt
    rcases Nat.eq_zero_or_pos (extW G w s(y, z)) with h | h
    · rw [h] at b2; simp at b2
    · exact h
  · exact val_other_lt hzx hzy J' e.1 e.2 h0 h1 h2

theorem newVal_lt (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (J : (e : G.edgeSet) → Fin (w e)) (f : (rerouteGraph G x y z).edgeSet) :
    newVal G w x y z (val J) f.1 < rerouteWeight G w x y z f := by
  have hne := G.ne_of_adj hxy
  have hq : val J s(x, y) < extW G w s(x, y) := val_lt_extW J _
  have ha : val J s(x, z) < extW G w s(x, z) := val_lt_extW J _
  have hb : val J s(y, z) < extW G w s(y, z) := val_lt_extW J _
  obtain ⟨f, hf⟩ := f
  unfold newVal
  split_ifs with h1 h2
  · subst h1; rw [rw_xz G w hne hzx hzy hf]
    have : val J s(x, z) + extW G w s(x, z) * val J s(x, y) <
        extW G w s(x, z) * (val J s(x, y) + 1) := by nlinarith
    calc _ < _ := this
      _ ≤ extW G w s(x, z) * extW G w s(x, y) := Nat.mul_le_mul_left _ hq
      _ = _ := Nat.mul_comm _ _
  · subst h2; rw [rw_yz G w hne hzx hzy hf]
    have : val J s(y, z) + extW G w s(y, z) * val J s(x, y) <
        extW G w s(y, z) * (val J s(x, y) + 1) := by nlinarith
    calc _ < _ := this
      _ ≤ extW G w s(y, z) * extW G w s(x, y) := Nat.mul_le_mul_left _ hq
      _ = _ := Nat.mul_comm _ _
  · rw [rw_other G w f hf h1 h2]
    exact val_lt_extW J f


noncomputable def PhiM (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) :
    (e : G.edgeSet) → Fin (w e) :=
  fun e => ⟨oldVal G w x y z (val J') e.1, oldVal_lt hxy hzx hzy J' e⟩

noncomputable def PsiM (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (J : (e : G.edgeSet) → Fin (w e)) :
    (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e) :=
  fun f => ⟨newVal G w x y z (val J) f.1, newVal_lt hxy hzx hzy J f⟩

theorem val_Phi (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y) (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) (e : Sym2 (Fin n))
    (he : e ∈ G.edgeSet) : val (PhiM hxy hzx hzy J') e = oldVal G w x y z (val J') e := by
  rw [val_of_mem _ _ he]; rfl

theorem val_Psi (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y) (J : (e : G.edgeSet) → Fin (w e)) (f : Sym2 (Fin n))
    (hf : f ∈ (rerouteGraph G x y z).edgeSet) :
    val (PsiM hxy hzx hzy J) f = newVal G w x y z (val J) f := by
  rw [val_of_mem _ _ hf]; rfl

theorem val_not_mem {H : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ}
    (J : (e : H.edgeSet) → Fin (u e)) (f : Sym2 (Fin n)) (h : f ∉ H.edgeSet) : val J f = 0 := by
  unfold val; simp [h]

theorem extW_not_mem (f : Sym2 (Fin n)) (h : f ∉ G.edgeSet) : extW G w f = 1 := by
  unfold extW; simp [h]

theorem ext_of_val {H : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ}
    (J1 J2 : (e : H.edgeSet) → Fin (u e)) (h : ∀ f, f ∈ H.edgeSet → val J1 f = val J2 f) :
    J1 = J2 := by
  funext e; apply Fin.ext
  have := h e.1 e.2
  rwa [val_of_mem _ _ e.2, val_of_mem _ _ e.2] at this

theorem h1_law (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y) (J : (e : G.edgeSet) → Fin (w e)) :
    PhiM hxy hzx hzy (PsiM hxy hzx hzy J) = J := by
  have hne := G.ne_of_adj hxy
  have n1 := sym_ne1 hne hzx hzy; have n2 := sym_ne2 hne hzx hzy; have n3 := sym_ne3 hne hzx hzy
  have hm1 := (mem_reroute G x y z s(x, z) hzx hzy).2 (Or.inr (Or.inl rfl))
  have hm2 := (mem_reroute G x y z s(y, z) hzx hzy).2 (Or.inr (Or.inr rfl))
  have ha : val J s(x, z) < extW G w s(x, z) := val_lt_extW J _
  have hb : val J s(y, z) < extW G w s(y, z) := val_lt_extW J _
  have ha0 : 0 < extW G w s(x, z) := by omega
  have hb0 : 0 < extW G w s(y, z) := by omega
  apply ext_of_val; intro e he
  rw [val_Phi _ _ _ _ e he]
  unfold oldVal
  rw [val_Psi _ _ _ _ _ hm1, val_Psi _ _ _ _ _ hm2]
  unfold newVal
  simp only [if_true, Ne.symm n3, if_false]
  split_ifs with h0 h1 h2
  · subst h0; rw [Nat.add_mul_div_left _ _ ha0, Nat.div_eq_of_lt ha]; simp
  · subst h1; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · subst h2; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · have hm := (mem_reroute G x y z e hzx hzy).2 (Or.inl ⟨he, h0⟩)
    rw [val_Psi _ _ _ _ _ hm]; unfold newVal; simp [h1, h2]

/-- the delta constraint -/
def deltaP (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) : Prop :=
  val J' s(x, z) / extW G w s(x, z) = val J' s(y, z) / extW G w s(y, z)

theorem h2_law (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y) (J : (e : G.edgeSet) → Fin (w e)) :
    deltaP (PsiM hxy hzx hzy J) := by
  have hne := G.ne_of_adj hxy
  have n3 := sym_ne3 hne hzx hzy
  have hm1 := (mem_reroute G x y z s(x, z) hzx hzy).2 (Or.inr (Or.inl rfl))
  have hm2 := (mem_reroute G x y z s(y, z) hzx hzy).2 (Or.inr (Or.inr rfl))
  have ha : val J s(x, z) < extW G w s(x, z) := val_lt_extW J _
  have hb : val J s(y, z) < extW G w s(y, z) := val_lt_extW J _
  unfold deltaP
  rw [val_Psi _ _ _ _ _ hm1, val_Psi _ _ _ _ _ hm2]
  unfold newVal
  simp only [if_true, Ne.symm n3, if_false]
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb]

theorem h3_law (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y) (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) (hd : deltaP J') :
    PsiM hxy hzx hzy (PhiM hxy hzx hzy J') = J' := by
  have hne := G.ne_of_adj hxy
  have n1 := sym_ne1 hne hzx hzy; have n2 := sym_ne2 hne hzx hzy; have n3 := sym_ne3 hne hzx hzy
  have hxyE : s(x, y) ∈ G.edgeSet := hxy
  apply ext_of_val; intro f hf
  rw [val_Psi _ _ _ _ _ hf]
  unfold newVal
  have kxy : val (PhiM hxy hzx hzy J') s(x, y) = val J' s(x, z) / extW G w s(x, z) := by
    rw [val_Phi _ _ _ _ _ hxyE]; unfold oldVal; simp
  have kxz : val (PhiM hxy hzx hzy J') s(x, z) = val J' s(x, z) % extW G w s(x, z) := by
    by_cases h : s(x, z) ∈ G.edgeSet
    · rw [val_Phi _ _ _ _ _ h]; unfold oldVal; simp [Ne.symm n1]
    · rw [val_not_mem _ _ h, extW_not_mem _ h, Nat.mod_one]
  have kyz : val (PhiM hxy hzx hzy J') s(y, z) = val J' s(y, z) % extW G w s(y, z) := by
    by_cases h : s(y, z) ∈ G.edgeSet
    · rw [val_Phi _ _ _ _ _ h]; unfold oldVal; simp [Ne.symm n2, Ne.symm n3]
    · rw [val_not_mem _ _ h, extW_not_mem _ h, Nat.mod_one]
  split_ifs with h1 h2
  · subst h1; rw [kxz, kxy, Nat.mod_add_div]
  · subst h2; rw [kyz, kxy, hd, Nat.mod_add_div]
  · rcases (mem_reroute G x y z f hzx hzy).1 hf with ⟨hfE, h0⟩ | h | h
    · rw [val_Phi _ _ _ _ _ hfE]; unfold oldVal; simp [h0, h1, h2]
    · exact absurd h h1
    · exact absurd h h2


end reroute

section tens
variable {n d : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ) (x y z : Fin n)

noncomputable def kv {v : Fin n} (k : (e : (rerouteGraph G x y z).incidenceSet v) →
    Fin (rerouteWeight G w x y z ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩))
    (f : Sym2 (Fin n)) : ℕ :=
  if h : f ∈ (rerouteGraph G x y z).incidenceSet v then (k ⟨f, h⟩).val else 0

noncomputable def oldLoc (v : Fin n) (k : (e : (rerouteGraph G x y z).incidenceSet v) →
    Fin (rerouteWeight G w x y z ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩))
    (e : Sym2 (Fin n)) : ℕ :=
  if e = s(x, y) then
    (if v = x then kv G w x y z k s(x, z) / extW G w s(x, z)
      else kv G w x y z k s(y, z) / extW G w s(y, z))
  else oldVal G w x y z (kv G w x y z k) e

noncomputable def phiNew (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ) :
    (v : Fin n) → Fin d → ((e : (rerouteGraph G x y z).incidenceSet v) →
      Fin (rerouteWeight G w x y z ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩)) → ℂ :=
  fun v i k =>
    if h : ∀ e : G.incidenceSet v, oldLoc G w x y z v k e.1 < w ⟨e.1, G.incidenceSet_subset v e.2⟩ then
      (if v = z then
        (if kv G w x y z k s(x, z) / extW G w s(x, z) = kv G w x y z k s(y, z) / extW G w s(y, z)
          then 1 else 0) else 1) * φ v i (fun e => ⟨oldLoc G w x y z v k e.1, h e⟩)
    else 0

variable {G w x y z}

theorem kv_loc (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e))
    (v : Fin n) (f : Sym2 (Fin n)) (hf : f ∈ (rerouteGraph G x y z).edgeSet) (hv : v ∈ f) :
    kv G w x y z (fun e => J' ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩) f = val J' f := by
  unfold kv
  have : f ∈ (rerouteGraph G x y z).incidenceSet v := ⟨hf, hv⟩
  rw [dif_pos this, val_of_mem _ _ hf]

theorem oldLoc_eq (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) (hd : deltaP J')
    (v : Fin n) (e : Sym2 (Fin n)) (he : e ∈ G.incidenceSet v) :
    oldLoc G w x y z v (fun e => J' ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩) e =
      oldVal G w x y z (val J') e := by
  have hm1 := (mem_reroute G x y z s(x, z) hzx hzy).2 (Or.inr (Or.inl rfl))
  have hm2 := (mem_reroute G x y z s(y, z) hzx hzy).2 (Or.inr (Or.inr rfl))
  obtain ⟨heE, hve⟩ := he
  unfold oldLoc
  split_ifs with h0 h1
  · subst h0; subst h1
    rw [kv_loc J' _ _ hm1 (Sym2.mem_mk_left _ _)]; unfold oldVal; simp
  · subst h0
    have hvy : v = y := by
      rcases Sym2.mem_iff.1 hve with h | h
      · exact absurd h h1
      · exact h
    subst hvy
    rw [kv_loc J' _ _ hm2 (Sym2.mem_mk_left _ _)]; unfold oldVal; simp only [if_true]
    exact hd.symm
  · unfold oldVal
    split_ifs with h2 h3
    · subst h2; rw [kv_loc J' _ _ hm1 hve]
    · subst h3; rw [kv_loc J' _ _ hm2 hve]
    · have hm := (mem_reroute G x y z e hzx hzy).2 (Or.inl ⟨heE, h0⟩)
      rw [kv_loc J' _ _ hm hve]

theorem factor_eq (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ)
    (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) (hd : deltaP J')
    (v : Fin n) (c : Fin d) :
    phiNew G w x y z φ v c (fun e => J' ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩) =
      φ v c (fun e => PhiM hxy hzx hzy J' ⟨e.1, G.incidenceSet_subset v e.2⟩) := by
  have hm1 := (mem_reroute G x y z s(x, z) hzx hzy).2 (Or.inr (Or.inl rfl))
  have hm2 := (mem_reroute G x y z s(y, z) hzx hzy).2 (Or.inr (Or.inr rfl))
  have hb : ∀ e : G.incidenceSet v, oldLoc G w x y z v
      (fun e => J' ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩) e.1 <
        w ⟨e.1, G.incidenceSet_subset v e.2⟩ := by
    intro e; rw [oldLoc_eq hxy hzx hzy J' hd v e.1 e.2]
    exact oldVal_lt hxy hzx hzy J' ⟨e.1, G.incidenceSet_subset v e.2⟩
  unfold phiNew
  rw [dif_pos hb]
  have hfac : (if v = z then
        (if kv G w x y z (fun e => J' ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩) s(x, z) /
            extW G w s(x, z) = kv G w x y z
              (fun e => J' ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset v e.2⟩) s(y, z) /
                extW G w s(y, z) then (1 : ℂ) else 0) else 1) = 1 := by
    split_ifs with h1 h2
    · rfl
    · subst h1
      exact absurd (by rw [kv_loc J' _ _ hm1 (Sym2.mem_mk_right _ _),
        kv_loc J' _ _ hm2 (Sym2.mem_mk_right _ _)]; exact hd) h2
    · rfl
  rw [hfac, one_mul]
  congr 1; funext e; apply Fin.ext
  exact oldLoc_eq hxy hzx hzy J' hd v e.1 e.2

theorem factor_zero (hzx : z ≠ x) (hzy : z ≠ y)
    (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ)
    (J' : (e : (rerouteGraph G x y z).edgeSet) → Fin (rerouteWeight G w x y z e)) (hd : ¬ deltaP J')
    (c : Fin d) :
    phiNew G w x y z φ z c (fun e => J' ⟨e.1, (rerouteGraph G x y z).incidenceSet_subset z e.2⟩) = 0 := by
  have hm1 := (mem_reroute G x y z s(x, z) hzx hzy).2 (Or.inr (Or.inl rfl))
  have hm2 := (mem_reroute G x y z s(y, z) hzx hzy).2 (Or.inr (Or.inr rfl))
  unfold phiNew
  split_ifs with h1 h2 h3
  · exact absurd (by rw [kv_loc J' _ _ hm1 (Sym2.mem_mk_right _ _),
      kv_loc J' _ _ hm2 (Sym2.mem_mk_right _ _)] at h3; exact h3) hd
  · simp
  · exact absurd rfl h2
  · rfl

theorem reroute_tns (hxy : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ) :
    tnState (rerouteGraph G x y z) (rerouteWeight G w x y z) (phiNew G w x y z φ) =
      tnState G w φ := by
  apply transfer φ (phiNew G w x y z φ) (PhiM hxy hzx hzy) (PsiM hxy hzx hzy) deltaP
    (h1_law hxy hzx hzy) (h2_law hxy hzx hzy) (h3_law hxy hzx hzy)
  intro i J'
  by_cases hd : deltaP J'
  · rw [if_pos hd]
    exact Finset.prod_congr rfl (fun v _ => factor_eq hxy hzx hzy φ J' hd v (i v))
  · rw [if_neg hd]
    exact Finset.prod_eq_zero (Finset.mem_univ z) (factor_zero hzx hzy φ J' hd (i z))

end tens

theorem tns_pos {n d : ℕ} {H : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ} {ψ : (Fin n → Fin d) → ℂ}
    (hψ : ψ ∈ TNS d H u) (e : H.edgeSet) : 1 ≤ u e := by
  by_contra h0
  have h : u e = 0 := by omega
  obtain ⟨⟨φ, rfl⟩, hn⟩ := hψ
  haveI : IsEmpty ((e : H.edgeSet) → Fin (u e)) := ⟨fun J => absurd (J e).2 (by omega)⟩
  have hz : ∀ i, tnState H u φ i = 0 := by
    intro i; unfold tnState; simp
  simp [hz] at hn

theorem tns_chi {n d : ℕ} {H : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ} {ψ : (Fin n → Fin d) → ℂ}
    (hψ : ψ ∈ TNS d H u) (χ : ℕ) (hχ : ∀ e, u e ≤ χ) : ψ ∈ TNSchi d H χ :=
  Set.mem_iUnion₂.2 ⟨u, fun e => ⟨tns_pos hψ e, hχ e⟩, hψ⟩

theorem reroute_mem {n d : ℕ} {G : SimpleGraph (Fin n)} {w : G.edgeSet → ℕ}
    {ψ : (Fin n → Fin d) → ℂ} (hψ : ψ ∈ TNS d G w) {x y z : Fin n} (hxy : G.Adj x y)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    ψ ∈ TNS d (rerouteGraph G x y z) (rerouteWeight G w x y z) := by
  obtain ⟨⟨φ, rfl⟩, hn⟩ := hψ
  exact ⟨⟨phiNew G w x y z φ, (reroute_tns hxy hzx hzy φ).symm⟩, hn⟩


theorem sig_eq {n : ℕ} {G1 G2 : SimpleGraph (Fin n)} (w1 : G1.edgeSet → ℕ) (w2 : G2.edgeSet → ℕ)
    (h : G1 = G2) (hw : ∀ f (h1 : f ∈ G1.edgeSet) (h2 : f ∈ G2.edgeSet), w1 ⟨f, h1⟩ = w2 ⟨f, h2⟩) :
    (⟨G1, w1⟩ : Σ G : SimpleGraph (Fin n), G.edgeSet → ℕ) = ⟨G2, w2⟩ := by
  subst h; congr; funext f; exact hw f.1 f.2 f.2

section mps
variable {n : ℕ} (π : Equiv.Perm (Fin n))

def lo (e : Sym2 (Fin n)) : ℕ :=
  Sym2.lift ⟨fun a b => min (π a).val (π b).val, fun _ _ => min_comm _ _⟩ e
def hi (e : Sym2 (Fin n)) : ℕ :=
  Sym2.lift ⟨fun a b => max (π a).val (π b).val, fun _ _ => max_comm _ _⟩ e

theorem lo_mk (a b : Fin n) : lo π s(a, b) = min (π a).val (π b).val := rfl
theorem hi_mk (a b : Fin n) : hi π s(a, b) = max (π a).val (π b).val := rfl

theorem lo_le_hi (f : Sym2 (Fin n)) : lo π f ≤ hi π f := by
  induction f using Sym2.ind with
  | h a b => rw [lo_mk, hi_mk]; omega

theorem hi_lt (f : Sym2 (Fin n)) : hi π f < n := by
  induction f using Sym2.ind with
  | h a b => rw [hi_mk]; have := (π a).2; have := (π b).2; omega

theorem sym2_eq_of_pos (f g : Sym2 (Fin n)) (h1 : lo π f = lo π g) (h2 : hi π f = hi π g) :
    f = g := by
  induction f using Sym2.ind with
  | h a b =>
  induction g using Sym2.ind with
  | h c e =>
  rw [lo_mk, lo_mk] at h1; rw [hi_mk, hi_mk] at h2
  rcases le_total (π a).val (π b).val with hab | hab <;>
    rcases le_total (π c).val (π e).val with hce | hce
  · have h3 : π a = π c := Fin.ext (by omega)
    have h4 : π b = π e := Fin.ext (by omega)
    rw [π.injective h3, π.injective h4]
  · have h3 : π a = π e := Fin.ext (by omega)
    have h4 : π b = π c := Fin.ext (by omega)
    rw [π.injective h3, π.injective h4, Sym2.eq_swap]
  · have h3 : π b = π c := Fin.ext (by omega)
    have h4 : π a = π e := Fin.ext (by omega)
    rw [π.injective h3, π.injective h4, Sym2.eq_swap]
  · have h3 : π b = π e := Fin.ext (by omega)
    have h4 : π a = π c := Fin.ext (by omega)
    rw [π.injective h3, π.injective h4]

theorem not_diag_of_lt (f : Sym2 (Fin n)) (h : lo π f < hi π f) : ¬ f.IsDiag := by
  induction f using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff]; rintro rfl; rw [lo_mk, hi_mk] at h; omega

theorem mem_cut_iff (G : SimpleGraph (Fin n)) (j : Fin n) (e : G.edgeSet) :
    e ∈ cut G (Finset.univ.filter fun v => π v ≤ j) ↔ lo π e.1 ≤ j.val ∧ j.val < hi π e.1 := by
  unfold cut
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨f, hf⟩ := e
  simp only
  induction f using Sym2.ind with
  | h a b =>
  rw [lo_mk, hi_mk]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    have hu' : (π u).val ≤ j.val := hu
    have hv' : ¬ (π v).val ≤ j.val := hv
    rcases Sym2.eq_iff.1 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro h
    rcases le_total (π a).val (π b).val with hab | hab
    · refine ⟨a, ?_, b, ?_, rfl⟩
      · show (π a).val ≤ j.val; omega
      · show ¬ (π b).val ≤ j.val; omega
    · refine ⟨b, ?_, a, ?_, Sym2.eq_swap⟩
      · show (π b).val ≤ j.val; omega
      · show ¬ (π a).val ≤ j.val; omega

end mps

section chain
variable {n : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ) (π : Equiv.Perm (Fin n))

def cov (s : G.edgeSet → ℕ) (e : G.edgeSet) (f : Sym2 (Fin n)) : Prop :=
  (hi π f = lo π f + 1 ∧ lo π e.1 ≤ lo π f ∧ lo π f < s e) ∨ (lo π f = s e ∧ hi π f = hi π e.1)

def Valid (s : G.edgeSet → ℕ) : Prop := ∀ e, lo π e.1 ≤ s e ∧ s e < hi π e.1

noncomputable def HG (s : G.edgeSet → ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {f | ∃ e, cov G π s e f}

noncomputable def wH (s : G.edgeSet → ℕ) : (HG G π s).edgeSet → ℕ :=
  fun f => ∏ e ∈ Finset.univ.filter (fun e => cov G π s e f.1), w e

noncomputable def WG (s : G.edgeSet → ℕ) : Σ H : SimpleGraph (Fin n), H.edgeSet → ℕ :=
  ⟨HG G π s, wH G w π s⟩

variable {G w π}

theorem cov_lt {s : G.edgeSet → ℕ} (hv : Valid G π s) {e f} (h : cov G π s e f) :
    lo π f < hi π f := by
  have := hv e
  rcases h with h | h <;> omega

theorem mem_HG {s : G.edgeSet → ℕ} (hv : Valid G π s) (f : Sym2 (Fin n)) :
    f ∈ (HG G π s).edgeSet ↔ ∃ e, cov G π s e f := by
  unfold HG
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · rintro ⟨h, _⟩; exact h
  · rintro ⟨e, he⟩; exact ⟨⟨e, he⟩, not_diag_of_lt π f (cov_lt hv he)⟩

theorem extW_HG {s : G.edgeSet → ℕ} (hv : Valid G π s) (f : Sym2 (Fin n)) :
    extW (HG G π s) (wH G w π s) f = ∏ e ∈ Finset.univ.filter (fun e => cov G π s e f), w e := by
  by_cases h : f ∈ (HG G π s).edgeSet
  · rw [extW_of_mem _ _ _ h]; rfl
  · rw [extW_not_mem _ h]
    have : Finset.univ.filter (fun e => cov G π s e f) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hc; exact h ((mem_HG hv f).2 ⟨e, hc⟩)
    rw [this, Finset.prod_empty]

theorem lo_lt_hi_edge (e : G.edgeSet) : lo π e.1 < hi π e.1 := by
  obtain ⟨f, hf⟩ := e
  induction f using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := G.ne_of_adj hf
    have : (π a).val ≠ (π b).val := fun h => hab (π.injective (Fin.ext h))
    show lo π s(a, b) < hi π s(a, b)
    rw [lo_mk, hi_mk]; omega

theorem valid_init : Valid G π (fun e => lo π e.1) := fun e => ⟨le_rfl, lo_lt_hi_edge e⟩

theorem cov_init (e : G.edgeSet) (f : Sym2 (Fin n)) :
    cov G π (fun e => lo π e.1) e f ↔ f = e.1 := by
  unfold cov
  constructor
  · rintro (h | h)
    · dsimp only at h; omega
    · exact sym2_eq_of_pos π _ _ h.1 h.2
  · rintro rfl; exact Or.inr ⟨rfl, rfl⟩

theorem WG_init : WG G w π (fun e => lo π e.1) = ⟨G, w⟩ := by
  unfold WG
  have hg : HG G π (fun e => lo π e.1) = G := by
    rw [← SimpleGraph.edgeSet_inj]; ext f
    rw [mem_HG valid_init]
    simp only [cov_init]
    constructor
    · rintro ⟨e, rfl⟩; exact e.2
    · intro h; exact ⟨⟨f, h⟩, rfl⟩
  apply sig_eq _ _ hg
  intro f h1 h2
  unfold wH
  have : Finset.univ.filter (fun e => cov G π (fun e => lo π e.1) e f) = {⟨f, h2⟩} := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, cov_init]
    constructor
    · intro h; exact Subtype.ext h.symm
    · rintro rfl; rfl
  simp only
  rw [this, Finset.prod_singleton]

end chain

section step
variable {n : ℕ} {G : SimpleGraph (Fin n)} {w : G.edgeSet → ℕ} (π : Equiv.Perm (Fin n))

def adv (s : G.edgeSet → ℕ) (e0 : G.edgeSet) : G.edgeSet → ℕ :=
  fun e => if s e = s e0 ∧ hi π e.1 = hi π e0.1 then s e + 1 else s e

variable {π}

theorem valid_adv {s : G.edgeSet → ℕ} (hv : Valid G π s) (e0 : G.edgeSet)
    (hlong : s e0 + 1 < hi π e0.1) : Valid G π (adv π s e0) := by
  intro e; have := hv e; unfold adv
  split_ifs with h
  · omega
  · exact this

theorem cov_adv_E0 {s : G.edgeSet → ℕ} (hv : Valid G π s) (e0 e : G.edgeSet)
    (he : s e = s e0 ∧ hi π e.1 = hi π e0.1) (f : Sym2 (Fin n)) :
    cov G π (adv π s e0) e f ↔
      (cov G π s e f ∧ ¬ (lo π f = s e0 ∧ hi π f = hi π e0.1)) ∨
        (lo π f = s e0 ∧ hi π f = s e0 + 1) ∨ (lo π f = s e0 + 1 ∧ hi π f = hi π e0.1) := by
  have := hv e
  unfold cov adv
  rw [if_pos he]
  omega

theorem cov_adv_not {s : G.edgeSet → ℕ} (e0 e : G.edgeSet)
    (he : ¬ (s e = s e0 ∧ hi π e.1 = hi π e0.1)) (f : Sym2 (Fin n)) :
    cov G π (adv π s e0) e f ↔ cov G π s e f := by
  unfold cov adv; rw [if_neg he]

theorem not_xy_of_cov {s : G.edgeSet → ℕ} (e0 e : G.edgeSet) (hlong : s e0 + 1 < hi π e0.1)
    (he : ¬ (s e = s e0 ∧ hi π e.1 = hi π e0.1)) (f : Sym2 (Fin n)) (hc : cov G π s e f) :
    ¬ (lo π f = s e0 ∧ hi π f = hi π e0.1) := by
  unfold cov at hc; omega

theorem step {s : G.edgeSet → ℕ} (hv : Valid G π s) (e0 : G.edgeSet)
    (hlong : s e0 + 1 < hi π e0.1) :
    RerouteStep (WG G w π s) (WG G w π (adv π s e0)) := by
  have hv' := valid_adv hv e0 hlong
  have hh : hi π e0.1 < n := hi_lt π _
  set p := s e0 with hp
  set h := hi π e0.1 with hh'
  have hpn : p < n := by omega
  have hp1n : p + 1 < n := by omega
  set x := π.symm ⟨p, hpn⟩ with hx
  set y := π.symm ⟨h, hh⟩ with hy
  set z := π.symm ⟨p + 1, hp1n⟩ with hz
  have px : (π x).val = p := by simp [hx]
  have py : (π y).val = h := by simp [hy]
  have pz : (π z).val = p + 1 := by simp [hz]
  have cxy : ∀ f, f = s(x, y) ↔ lo π f = p ∧ hi π f = h := by
    intro f; constructor
    · rintro rfl; rw [lo_mk, hi_mk, px, py]; omega
    · intro hf; apply sym2_eq_of_pos π; · rw [lo_mk, px, py]; omega
      · rw [hi_mk, px, py]; omega
  have cxz : ∀ f, f = s(x, z) ↔ lo π f = p ∧ hi π f = p + 1 := by
    intro f; constructor
    · rintro rfl; rw [lo_mk, hi_mk, px, pz]; omega
    · intro hf; apply sym2_eq_of_pos π; · rw [lo_mk, px, pz]; omega
      · rw [hi_mk, px, pz]; omega
  have cyz : ∀ f, f = s(y, z) ↔ lo π f = p + 1 ∧ hi π f = h := by
    intro f; constructor
    · rintro rfl; rw [lo_mk, hi_mk, py, pz]; omega
    · intro hf; apply sym2_eq_of_pos π; · rw [lo_mk, py, pz]; omega
      · rw [hi_mk, py, pz]; omega
  have hzx : z ≠ x := by
    intro e; have : (π z).val = (π x).val := by rw [e]
    omega
  have hzy : z ≠ y := by
    intro e; have : (π z).val = (π y).val := by rw [e]
    omega
  have hE0 : s e0 = s e0 ∧ hi π e0.1 = hi π e0.1 := ⟨rfl, rfl⟩
  have hadj : (HG G π s).Adj x y := by
    rw [← SimpleGraph.mem_edgeSet, mem_HG hv]
    exact ⟨e0, Or.inr ⟨((cxy _).1 rfl).1, ((cxy _).1 rfl).2⟩⟩
  -- edge characterisation
  have hedge : ∀ f, f ∈ (HG G π (adv π s e0)).edgeSet ↔
      ((∃ e, cov G π s e f) ∧ ¬ (lo π f = p ∧ hi π f = h)) ∨
        (lo π f = p ∧ hi π f = p + 1) ∨ (lo π f = p + 1 ∧ hi π f = h) := by
    intro f
    rw [mem_HG hv']
    constructor
    · rintro ⟨e, he⟩
      by_cases hE : s e = s e0 ∧ hi π e.1 = hi π e0.1
      · rcases (cov_adv_E0 hv e0 e hE f).1 he with ⟨h1, h2⟩ | h1 | h1
        · exact Or.inl ⟨⟨e, h1⟩, h2⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      · have h1 := (cov_adv_not e0 e hE f).1 he
        exact Or.inl ⟨⟨e, h1⟩, not_xy_of_cov e0 e hlong hE f h1⟩
    · rintro (⟨⟨e, he⟩, h2⟩ | h1 | h1)
      · by_cases hE : s e = s e0 ∧ hi π e.1 = hi π e0.1
        · exact ⟨e, (cov_adv_E0 hv e0 e hE f).2 (Or.inl ⟨he, h2⟩)⟩
        · exact ⟨e, (cov_adv_not e0 e hE f).2 he⟩
      · exact ⟨e0, (cov_adv_E0 hv e0 e0 hE0 f).2 (Or.inr (Or.inl h1))⟩
      · exact ⟨e0, (cov_adv_E0 hv e0 e0 hE0 f).2 (Or.inr (Or.inr h1))⟩
  have hgraph : HG G π (adv π s e0) = rerouteGraph (HG G π s) x y z := by
    rw [← SimpleGraph.edgeSet_inj]; ext f
    rw [hedge f, mem_reroute (HG G π s) x y z f hzx hzy, mem_HG hv]
    simp only [ne_eq, cxy, cxz, cyz]
  refine ⟨x, y, z, hadj, hzx, hzy, ?_⟩
  show (⟨HG G π (adv π s e0), wH G w π (adv π s e0)⟩ : Σ H : SimpleGraph (Fin n), H.edgeSet → ℕ) =
    ⟨rerouteGraph (HG G π s) x y z, rerouteWeight (HG G π s) (wH G w π s) x y z⟩
  apply sig_eq _ _ hgraph
  intro f h1 h2
  have fxy : ∀ e, cov G π s e s(x, y) ↔ (s e = s e0 ∧ hi π e.1 = hi π e0.1) := by
    intro e; have := (cxy s(x, y)).1 rfl; unfold cov; omega
  unfold rerouteWeight
  simp only [extW_HG hv]
  unfold wH
  simp only
  split_ifs with hf1 hf2
  · -- f = xz
    have hpat := (cxz f).1 hf1
    subst hf1
    rw [← Finset.prod_union]
    · congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rw [fxy]
      by_cases hE : s e = s e0 ∧ hi π e.1 = hi π e0.1
      · exact iff_of_true ((cov_adv_E0 hv e0 e hE _).2 (Or.inr (Or.inl hpat))) (Or.inl hE)
      · rw [cov_adv_not e0 e hE _]; exact ⟨Or.inr, fun hh => hh.resolve_left hE⟩
    · rw [Finset.disjoint_filter]; intro e _ hE hc
      rw [fxy] at hE; unfold cov at hc; omega
  · -- f = yz
    have hpat := (cyz f).1 hf2
    subst hf2
    rw [← Finset.prod_union]
    · congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rw [fxy]
      by_cases hE : s e = s e0 ∧ hi π e.1 = hi π e0.1
      · exact iff_of_true ((cov_adv_E0 hv e0 e hE _).2 (Or.inr (Or.inr hpat))) (Or.inl hE)
      · rw [cov_adv_not e0 e hE _]; exact ⟨Or.inr, fun hh => hh.resolve_left hE⟩
    · rw [Finset.disjoint_filter]; intro e _ hE hc
      rw [fxy] at hE; unfold cov at hc; omega
  · have n1 : ¬ (lo π f = p ∧ hi π f = p + 1) := fun hc => hf1 ((cxz f).2 hc)
    have n2 : ¬ (lo π f = p + 1 ∧ hi π f = h) := fun hc => hf2 ((cyz f).2 hc)
    have n0 : ¬ (lo π f = p ∧ hi π f = h) := by
      rcases (hedge f).1 h1 with ⟨_, hc⟩ | hc | hc
      · exact hc
      · exact absurd hc n1
      · exact absurd hc n2
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hE : s e = s e0 ∧ hi π e.1 = hi π e0.1
    · rw [cov_adv_E0 hv e0 e hE f]
      exact ⟨fun hh => by rcases hh with ⟨hc, _⟩ | hc | hc
                          · exact hc
                          · exact absurd hc n1
                          · exact absurd hc n2,
        fun hc => Or.inl ⟨hc, n0⟩⟩
    · exact cov_adv_not e0 e hE f

end step

section final
variable {n : ℕ} {G : SimpleGraph (Fin n)} {w : G.edgeSet → ℕ} {π : Equiv.Perm (Fin n)}

def Final (π : Equiv.Perm (Fin n)) (s : G.edgeSet → ℕ) : Prop := ∀ e, ¬ (s e + 1 < hi π e.1)

theorem cov_final {s : G.edgeSet → ℕ} (hv : Valid G π s) (hf : Final π s) (e : G.edgeSet)
    (f : Sym2 (Fin n)) :
    cov G π s e f ↔ (hi π f = lo π f + 1 ∧ lo π e.1 ≤ lo π f ∧ lo π f < hi π e.1) := by
  have := hv e; have := hf e
  unfold cov; omega

theorem lift_min_val (f : Sym2 (Fin n)) :
    (Sym2.lift ⟨fun a b => min (π a) (π b), fun _ _ => min_comm _ _⟩ f).val = lo π f := by
  induction f using Sym2.ind with
  | h a b =>
    rw [lo_mk, Sym2.lift_mk]
    show (min (π a) (π b)).val = _
    rcases le_total (π a) (π b) with h | h
    · rw [min_eq_left h, min_eq_left (Fin.le_iff_val_le_val.mp h)]
    · rw [min_eq_right h, min_eq_right (Fin.le_iff_val_le_val.mp h)]

theorem mem_path_iff (f : Sym2 (Fin n)) :
    f ∈ (pathOrd π).edgeSet ↔ hi π f = lo π f + 1 := by
  induction f using Sym2.ind with
  | h a b =>
    rw [SimpleGraph.mem_edgeSet, lo_mk, hi_mk]
    unfold pathOrd
    rw [SimpleGraph.comap_adj, SimpleGraph.pathGraph_adj]
    omega

def FinalProps (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ) (π : Equiv.Perm (Fin n))
    (A : Σ H : SimpleGraph (Fin n), H.edgeSet → ℕ) : Prop :=
  (∀ u v, A.1.Adj u v → (pathOrd π).Adj u v) ∧
  (∀ f : A.1.edgeSet, ∃ h : f.1 ∈ (pathOrd π).edgeSet, A.2 f = wP G w π ⟨f.1, h⟩) ∧
  (∀ f : (pathOrd π).edgeSet, f.1 ∉ A.1.edgeSet → wP G w π f = 1)

theorem finalProps_WG {s : G.edgeSet → ℕ} (hv : Valid G π s) (hf : Final π s) :
    FinalProps G w π (WG G w π s) := by
  have edge_path : ∀ f, f ∈ (HG G π s).edgeSet → f ∈ (pathOrd π).edgeSet := by
    intro f hfe
    obtain ⟨e, he⟩ := (mem_HG hv f).1 hfe
    exact (mem_path_iff f).2 ((cov_final hv hf e f).1 he).1
  refine ⟨fun u v huv => edge_path s(u, v) huv, fun f => ⟨edge_path f.1 f.2, ?_⟩, ?_⟩
  · show wH G w π s f = _
    unfold wH wP
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext e
    rw [Finset.mem_filter, mem_cut_iff, lift_min_val]
    simp only [Finset.mem_univ, true_and]
    rw [cov_final hv hf e f.1]
    have hpe := (mem_path_iff (π := π) f.1).1 (edge_path f.1 f.2)
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨hpe, h1, h2⟩
  · intro f hnot
    unfold wP
    apply Finset.prod_eq_one
    intro e he
    exfalso
    rw [mem_cut_iff, lift_min_val] at he
    apply hnot
    show f.1 ∈ (HG G π s).edgeSet
    rw [mem_HG hv]
    exact ⟨e, (cov_final hv hf e f.1).2 ⟨(mem_path_iff f.1).1 f.2, he.1, he.2⟩⟩

end final

section addtriv
variable {n d : ℕ} {H H' : SimpleGraph (Fin n)} {u : H.edgeSet → ℕ} {u' : H'.edgeSet → ℕ}

theorem extW_sub (hs : H.edgeSet ⊆ H'.edgeSet) (hw : ∀ f : H'.edgeSet, u' f = extW H u f.1)
    (f : Sym2 (Fin n)) : extW H' u' f = extW H u f := by
  by_cases h : f ∈ H'.edgeSet
  · rw [extW_of_mem _ _ _ h, hw]
  · rw [extW_not_mem _ h, extW_not_mem _ (fun h' => h (hs h'))]

noncomputable def PhiT (hs : H.edgeSet ⊆ H'.edgeSet) (hw : ∀ f : H'.edgeSet, u' f = extW H u f.1)
    (J' : (e : H'.edgeSet) → Fin (u' e)) : (e : H.edgeSet) → Fin (u e) :=
  fun e => ⟨val J' e.1, by
    have := val_lt_extW J' e.1
    rwa [extW_sub hs hw, extW_of_mem _ _ _ e.2] at this⟩

noncomputable def PsiT (hs : H.edgeSet ⊆ H'.edgeSet) (hw : ∀ f : H'.edgeSet, u' f = extW H u f.1)
    (J : (e : H.edgeSet) → Fin (u e)) : (e : H'.edgeSet) → Fin (u' e) :=
  fun f => ⟨val J f.1, by have := val_lt_extW J f.1; rwa [← hw] at this⟩

theorem val_PhiT (hs : H.edgeSet ⊆ H'.edgeSet) (hw : ∀ f : H'.edgeSet, u' f = extW H u f.1)
    (J' : (e : H'.edgeSet) → Fin (u' e)) (g : Sym2 (Fin n)) : val (PhiT hs hw J') g = val J' g := by
  by_cases h : g ∈ H.edgeSet
  · rw [val_of_mem _ _ h]; rfl
  · rw [val_not_mem _ _ h]
    have := val_lt_extW J' g
    rw [extW_sub hs hw, extW_not_mem _ h] at this
    omega

theorem val_PsiT (hs : H.edgeSet ⊆ H'.edgeSet) (hw : ∀ f : H'.edgeSet, u' f = extW H u f.1)
    (J : (e : H.edgeSet) → Fin (u e)) (g : Sym2 (Fin n)) : val (PsiT hs hw J) g = val J g := by
  by_cases h : g ∈ H'.edgeSet
  · rw [val_of_mem _ _ h]; rfl
  · rw [val_not_mem _ _ h, val_not_mem _ _ (fun h' => h (hs h'))]

theorem tns_sub (hs : H.edgeSet ⊆ H'.edgeSet) (hw : ∀ f : H'.edgeSet, u' f = extW H u f.1)
    {ψ : (Fin n → Fin d) → ℂ} (hψ : ψ ∈ TNS d H u) : ψ ∈ TNS d H' u' := by
  obtain ⟨⟨φ, rfl⟩, hn⟩ := hψ
  have hinc : ∀ v (e : H.incidenceSet v), e.1 ∈ H'.incidenceSet v :=
    fun v e => ⟨hs e.2.1, e.2.2⟩
  have hwe : ∀ v (e : H.incidenceSet v),
      u' ⟨e.1, H'.incidenceSet_subset v (hinc v e)⟩ = u ⟨e.1, H.incidenceSet_subset v e.2⟩ := by
    intro v e
    rw [hw, extW_of_mem _ _ _ (H.incidenceSet_subset v e.2)]
  let φ2 : (v : Fin n) → Fin d → ((e : H'.incidenceSet v) →
      Fin (u' ⟨e.1, H'.incidenceSet_subset v e.2⟩)) → ℂ :=
    fun v i k => φ v i (fun e => Fin.cast (hwe v e) (k ⟨e.1, hinc v e⟩))
  refine ⟨⟨φ2, ?_⟩, hn⟩
  symm
  apply transfer φ φ2 (PhiT hs hw) (PsiT hs hw) (fun _ => True)
  · intro J; apply ext_of_val; intro f _; rw [val_PhiT, val_PsiT]
  · intro J; trivial
  · intro J' _; apply ext_of_val; intro f _; rw [val_PsiT, val_PhiT]
  · intro i J'
    rw [if_pos trivial]
    apply Finset.prod_congr rfl
    intro v _
    show φ v (i v) _ = φ v (i v) _
    congr 1
    funext e
    apply Fin.ext
    simp only [Fin.val_cast]
    have := val_PhiT hs hw J' e.1
    rw [val_of_mem _ _ (H.incidenceSet_subset v e.2), val_of_mem _ _ (hs (H.incidenceSet_subset v e.2))] at this
    exact this.symm

end addtriv

section chainthm
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {w : G.edgeSet → ℕ} {π : Equiv.Perm (Fin n)}

noncomputable def Pot (π : Equiv.Perm (Fin n)) (s : G.edgeSet → ℕ) : ℕ := ∑ e, (hi π e.1 - 1 - s e)

theorem pot_adv_lt {s : G.edgeSet → ℕ} (hv : Valid G π s) (e0 : G.edgeSet)
    (hlong : s e0 + 1 < hi π e0.1) : Pot π (adv π s e0) < Pot π s := by
  have hv' := valid_adv hv e0 hlong
  apply Finset.sum_lt_sum
  · intro e _
    have := hv e; have := hv' e
    have : s e ≤ adv π s e0 e := by unfold adv; split_ifs <;> omega
    omega
  · refine ⟨e0, Finset.mem_univ _, ?_⟩
    have : adv π s e0 e0 = s e0 + 1 := by unfold adv; rw [if_pos ⟨rfl, rfl⟩]
    omega

theorem final_of_pot {s : G.edgeSet → ℕ} (hp : Pot π s = 0) : Final π s := by
  intro e he
  have : hi π e.1 - 1 - s e ≤ Pot π s :=
    Finset.single_le_sum (f := fun e => hi π e.1 - 1 - s e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)
  omega

theorem chain_base {s : G.edgeSet → ℕ} (hv : Valid G π s) (hf : Final π s) :
    ∃ (k : ℕ) (seq : Fin (k + 1) → Σ H : SimpleGraph (Fin n), H.edgeSet → ℕ),
      k ≤ Pot π s ∧ seq 0 = WG G w π s ∧ (∀ j : Fin k, RerouteStep (seq j.castSucc) (seq j.succ)) ∧
      FinalProps G w π (seq (Fin.last k)) :=
  ⟨0, fun _ => WG G w π s, Nat.zero_le _, rfl, fun j => j.elim0, finalProps_WG hv hf⟩

theorem chain : ∀ (m : ℕ) (s : G.edgeSet → ℕ), Valid G π s → Pot π s ≤ m →
    ∃ (k : ℕ) (seq : Fin (k + 1) → Σ H : SimpleGraph (Fin n), H.edgeSet → ℕ),
      k ≤ Pot π s ∧ seq 0 = WG G w π s ∧ (∀ j : Fin k, RerouteStep (seq j.castSucc) (seq j.succ)) ∧
      FinalProps G w π (seq (Fin.last k)) := by
  intro m
  induction m with
  | zero => intro s hv hp; exact chain_base hv (final_of_pot (by omega))
  | succ m ih =>
    intro s hv hp
    by_cases hfin : Final π s
    · exact chain_base hv hfin
    · unfold Final at hfin
      push Not at hfin
      obtain ⟨e0, hlong⟩ := hfin
      have hv' := valid_adv hv e0 hlong
      have hlt := pot_adv_lt hv e0 hlong
      obtain ⟨k, seq, hk, h0, hst, hfp⟩ := ih (adv π s e0) hv' (by omega)
      refine ⟨k + 1, Fin.cons (WG G w π s) seq, by omega, rfl, ?_, ?_⟩
      · intro j
        induction j using Fin.cases with
        | zero =>
          rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h0]
          exact step hv e0 hlong
        | succ i =>
          rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
          exact hst i
      · rw [← Fin.succ_last, Fin.cons_succ]
        exact hfp

theorem tns_of_final {A : Σ H : SimpleGraph (Fin n), H.edgeSet → ℕ} (hfp : FinalProps G w π A)
    {ψ : (Fin n → Fin d) → ℂ} (hψ : ψ ∈ TNS d A.1 A.2) : ψ ∈ TNS d (pathOrd π) (wP G w π) := by
  refine tns_sub (u := A.2) ?_ ?_ hψ
  · intro f hf
    induction f using Sym2.ind with
    | h a b => exact hfp.1 a b hf
  · intro f
    by_cases h : f.1 ∈ A.1.edgeSet
    · rw [extW_of_mem _ _ _ h]
      obtain ⟨h', he⟩ := hfp.2.1 ⟨f.1, h⟩
      rw [he]
    · rw [extW_not_mem _ h]; exact hfp.2.2 f h

theorem partA (π : Equiv.Perm (Fin n)) (w : G.edgeSet → ℕ) :
    TNS d G w ⊆ TNS d (pathOrd π) (wP G w π) := by
  intro ψ hψ
  obtain ⟨k, seq, _, h0, hst, hfp⟩ :=
    chain (G := G) (w := w) (π := π) _ (fun e => lo π e.1) valid_init le_rfl
  have mem : ∀ j : Fin (k + 1), ψ ∈ TNS d (seq j).1 (seq j).2 := by
    intro j
    induction j using Fin.induction with
    | zero => rw [h0, WG_init]; exact hψ
    | succ j ih =>
      obtain ⟨x, y, z, h1, h2, h3, hB⟩ := hst j
      rw [hB]
      exact reroute_mem ih h1 h2 h3
  exact tns_of_final hfp (mem (Fin.last k))

theorem count_le (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    Pot (G := G) π (fun e => lo π e.1) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val + 1 < n),
        (cut G (Finset.univ.filter fun v => π v ≤ j)).card := by
  set F := Finset.univ.filter (fun j : Fin n => j.val + 1 < n) with hF
  have key : ∀ e : G.edgeSet, hi π e.1 - 1 - lo π e.1 ≤
      (F.filter (fun j => e ∈ cut G (Finset.univ.filter fun v => π v ≤ j))).card := by
    intro e
    have hhi := hi_lt π e.1
    have sub : Finset.Ico (lo π e.1) (hi π e.1) ⊆
        (F.filter (fun j => e ∈ cut G (Finset.univ.filter fun v => π v ≤ j))).image Fin.val := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      refine Finset.mem_image.2 ⟨⟨m, by omega⟩, ?_, rfl⟩
      rw [Finset.mem_filter, hF, Finset.mem_filter, mem_cut_iff]
      exact ⟨⟨Finset.mem_univ _, by simp only; omega⟩, hm.1, hm.2⟩
    calc hi π e.1 - 1 - lo π e.1 ≤ (Finset.Ico (lo π e.1) (hi π e.1)).card := by
          rw [Nat.card_Ico]; omega
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ _ := Finset.card_image_le
  calc Pot π (fun e => lo π e.1) = ∑ e : G.edgeSet, (hi π e.1 - 1 - lo π e.1) := rfl
    _ ≤ ∑ e : G.edgeSet,
          (F.filter (fun j => e ∈ cut G (Finset.univ.filter fun v => π v ≤ j))).card :=
        Finset.sum_le_sum (fun e _ => key e)
    _ = ∑ e : G.edgeSet, ∑ j ∈ F,
          (if e ∈ cut G (Finset.univ.filter fun v => π v ≤ j) then 1 else 0) := by
        simp only [Finset.card_filter]
    _ = ∑ j ∈ F, ∑ e : G.edgeSet,
          (if e ∈ cut G (Finset.univ.filter fun v => π v ≤ j) then 1 else 0) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.card_filter]
        congr 1
        ext e; simp

theorem partE (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val + 1 < n),
        (cut G (Finset.univ.filter fun v => π v ≤ j)).card ≤ (n - 1) * cwOrd G π := by
  set F := Finset.univ.filter (fun j : Fin n => j.val + 1 < n) with hF
  have hcard : F.card ≤ n - 1 := by
    rw [← Finset.card_image_of_injective F Fin.val_injective, ← Finset.card_range (n - 1)]
    apply Finset.card_le_card
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
    rw [hF, Finset.mem_filter] at hj
    rw [Finset.mem_range]; omega
  calc _ ≤ F.card • cwOrd G π := Finset.sum_le_card_nsmul _ _ _ (fun j _ => by
          unfold cwOrd
          exact Finset.le_sup (f := fun i : Fin n => (cut G (Finset.univ.filter fun v => π v ≤ i)).card)
            (Finset.mem_univ j))
    _ = F.card * cwOrd G π := smul_eq_mul _ _
    _ ≤ (n - 1) * cwOrd G π := Nat.mul_le_mul_right _ hcard

theorem partB (π : Equiv.Perm (Fin n)) (χ : ℕ) (hχ : 1 ≤ χ) :
    TNSchi d G χ ⊆ TNSchi d (pathOrd π) (χ ^ cwOrd G π) := by
  intro ψ hψ
  obtain ⟨w, hw, hψw⟩ := Set.mem_iUnion₂.1 hψ
  apply tns_chi (partA π w hψw)
  intro f
  unfold wP
  refine le_trans (Finset.prod_le_pow_card _ _ _ (fun e _ => (hw e).2)) ?_
  apply Nat.pow_le_pow_right hχ
  unfold cwOrd
  exact Finset.le_sup (f := fun i : Fin n => (cut G (Finset.univ.filter fun v => π v ≤ i)).card)
    (Finset.mem_univ _)

end chainthm
end AgnosticTNS.Supplement.RR

open AgnosticTNS AgnosticTNS.Supplement

theorem solution (n d : ℕ) (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    (∀ w : G.edgeSet → ℕ, TNS d G w ⊆ TNS d (pathOrd π) (wP G w π)) ∧
    (∀ χ : ℕ, 1 ≤ χ → TNSchi d G χ ⊆ TNSchi d (pathOrd π) (χ ^ cwOrd G π)) ∧
    (∀ χ : ℕ, 1 ≤ χ → ∀ πs : Equiv.Perm (Fin n), cwOrd G πs = cwGraph G →
      TNSchi d G χ ⊆ TNSchi d (pathOrd πs) (χ ^ cwGraph G)) ∧
    (∀ w : G.edgeSet → ℕ, ∃ (k : ℕ) (seq : Fin (k + 1) → Σ H : SimpleGraph (Fin n), H.edgeSet → ℕ),
      k ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val + 1 < n),
        (cut G (Finset.univ.filter fun v => π v ≤ j)).card ∧
      seq 0 = ⟨G, w⟩ ∧ (∀ j : Fin k, RerouteStep (seq j.castSucc) (seq j.succ)) ∧
      (∀ u v, (seq (Fin.last k)).1.Adj u v → (pathOrd π).Adj u v) ∧
      (∀ f : (seq (Fin.last k)).1.edgeSet,
        ∃ h : f.1 ∈ (pathOrd π).edgeSet, (seq (Fin.last k)).2 f = wP G w π ⟨f.1, h⟩) ∧
      (∀ f : (pathOrd π).edgeSet, f.1 ∉ (seq (Fin.last k)).1.edgeSet → wP G w π f = 1)) ∧
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val + 1 < n),
        (cut G (Finset.univ.filter fun v => π v ≤ j)).card ≤ (n - 1) * cwOrd G π := by
  refine ⟨fun w => RR.partA π w, fun χ hχ => RR.partB π χ hχ, ?_, ?_, RR.partE G π⟩
  · intro χ hχ πs hπs
    rw [← hπs]
    exact RR.partB πs χ hχ
  · intro w
    obtain ⟨k, seq, hk, h0, hst, hfp⟩ :=
      RR.chain (G := G) (w := w) (π := π) _ (fun e => RR.lo π e.1) RR.valid_init le_rfl
    refine ⟨k, seq, le_trans hk (RR.count_le G π), ?_, hst, hfp.1, hfp.2.1, hfp.2.2⟩
    rw [h0, RR.WG_init]
