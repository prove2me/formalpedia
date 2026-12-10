-- Prove2me | solution 1 for GenSort.claim_3_10
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T12:32:32.162025+00:00
-- url     : https://prove2.me/submissions/93638ff8-7ab3-4145-8bc4-8a0ef7c40333

import Mathlib
import Definitions.hex_98.hex_0e.Def_GenSort_k0
import Definitions.hex_c2.hex_9f.Def_GenSort_dPar
import Definitions.hex_b2.hex_3a.Def_GenSort_sPar
import Definitions.hex_b4.hex_ad.Def_GenSort_tPar
import Definitions.hex_9d.hex_f2.Def_GenSort_AgreesOn
import Definitions.hex_21.hex_07.Def_GenSort_Split
import Definitions.hex_84.hex_1e.Def_GenSort_TieRules
import Definitions.hex_6d.hex_7c.Def_GenSort_TieRules_Valid
import Definitions.hex_1d.hex_6f.Def_GenSort_phasePMF
import Theorems.hex_22.hex_de.Thm_GenSort_claim_3_1
import Theorems.hex_24.hex_85.Thm_GenSort_claim_3_2
import Theorems.hex_a7.hex_ed.Thm_GenSort_claim_3_3
import Theorems.hex_3e.hex_1f.Thm_GenSort_claim_3_4

/- Khanna, Putterman and Song, §3.5, Claim 3.10. Keep the ceiling errors
   in all three parameters and bound the losses for every pass outcome. -/
open GenSort Finset
open scoped ENNReal
set_option maxHeartbeats 1400000
private lemma edges_card {n d : ℕ} {F : Finset (Sym2 (Fin n))}
    {σ : Equiv.Perm (Fin n)} (G : SimpleGraph (Fin n))
    (hFG : (↑F : Set (Sym2 (Fin n))) ⊆ G.edgeSet) (sp : Split F σ d) :
    (Hedges sp).card = F.card := by
  have eq : (orient F σ).image (fun p => s(p.1,p.2)) = F := by
    ext e
    constructor
    · intro he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hp).2.1
    · induction e using Sym2.inductionOn with
      | _ a b =>
        intro he
        have ne := σ.symm.injective.ne (G.ne_of_adj (show G.Adj a b from hFG he))
        rcases lt_or_gt_of_ne ne with lt | gt
        · exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,he,lt⟩,rfl⟩
        · have swap : s(b,a) = s(a,b) := Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)
          exact mem_image.mpr ⟨(b,a),mem_filter.mpr ⟨mem_univ _,swap.symm ▸ he,gt⟩,swap⟩
  unfold Hedges
  rw [card_image_iff.mpr (by
    intro a _ b _ h
    exact Prod.ext (congrArg (fun q => q.1.1) h) (congrArg (fun q => q.2.1) h))]
  refine (card_image_iff.mpr ?_).symm.trans (congrArg Finset.card eq)
  intro p hp q hq he
  rcases Sym2.eq_iff.mp he with h | ⟨h₁,h₂⟩
  · exact Prod.ext h.1 h.2
  · have lt := (mem_filter.mp hp).2.2
    rw [h₁,h₂] at lt
    exact (lt_asymm lt (mem_filter.mp hq).2.2).elim

private lemma union_bound {A B : Type*} [DecidableEq B] (I : Finset A)
    (f : A → Finset B) (c : ℝ) (h : ∀ a ∈ I, ((f a).card : ℝ) ≤ c) :
    ((I.biUnion f).card : ℝ) ≤ I.card * c := by
  calc
    _ ≤ ((∑ a ∈ I, (f a).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ I.card * c := by
      rw [Nat.cast_sum]
      simpa using sum_le_sum (s := I) h

private noncomputable def cost (n d : ℕ) : ℝ :=
  sPar n d * (4 * (d:ℝ) / (2^24 * Real.logb 2 n ^ 2)) * d + 2 * (n:ℝ) * tPar n d

private lemma deletions {n d : ℕ} {L R : Type} [DecidableEq L] [DecidableEq R]
    (E H : Finset (L × R)) (ℓ : L → Fin n) (r : R → Fin n) (π : Equiv.Perm (Fin n))
    (Fl : R → Prop) (good : FlagGood H ℓ r π d Fl)
    (sub : ∀ p ∈ E, p ∈ H ∧ ¬ Fl p.2)
    (deg : ∀ u, (H.filter fun p => p.1 = u).card ≤ d)
    (V : Finset R) (hV : V.card ≤ 2*n) (cover : ∀ p ∈ H, p.2 ∈ V)
    (S : Fin (sPar n d) → R) (Q : R → Finset L) (hQ : ∀ v, (Q v).card ≤ tPar n d) :
    ((removalSet E ℓ r π S Q).card : ℝ) ≤ cost n d := by
  classical
  let A := fun i => (badEdges E ℓ r π).filter fun p => p.2 = S i
  let M := univ.biUnion fun i => (A i).image Prod.fst
  let U := fun u => H.filter fun p => p.1 = u
  let T := fun v => (Q v).image fun u => (u,v)
  have hm : (M.card : ℝ) ≤ sPar n d * (4 * (d:ℝ) / (2^24 * Real.logb 2 n ^ 2)) := by
    rw [← Fintype.card_fin (sPar n d), ← card_univ]
    apply union_bound
    intro i _
    refine le_trans (Nat.cast_le.mpr card_image_le) ?_
    by_cases hv : Fl (S i)
    · have hz : A i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hb,he⟩ := mem_filter.mp hp
        exact (sub p (mem_filter.mp hb).1).2 (he.symm ▸ hv)
      rw [hz,card_empty,Nat.cast_zero]
      positivity
    · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ((good (S i)).2 hv)
      intro p hp
      simp only [A,badEdges,mem_filter] at hp ⊢
      exact ⟨⟨(sub p hp.1.1).1,hp.1.2⟩,hp.2⟩
  have inc : removalSet E ℓ r π S Q ⊆ M.biUnion U ∪ V.biUnion T := by
    rintro ⟨u,v⟩ hp
    simp only [removalSet,mem_filter] at hp
    obtain ⟨he,hp⟩ := hp
    have hh := (sub _ he).1
    rcases hp with ⟨i,hi,hb⟩ | hq
    · apply mem_union_left
      have hu : u ∈ M := mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr
        ⟨(u,S i),mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hb⟩,rfl⟩,rfl⟩⟩
      exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hh,rfl⟩⟩
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v,cover _ hh,mem_image.mpr ⟨u,hq,rfl⟩⟩)
  have hc := (card_le_card inc).trans (card_union_le _ _)
  refine le_trans (Nat.cast_le (α := ℝ) |>.mpr hc) ?_
  rw [Nat.cast_add]
  exact add_le_add ((union_bound M U d (fun u _ => Nat.cast_le.mpr (deg u))).trans
    (mul_le_mul_of_nonneg_right hm (by positivity)))
    ((union_bound V T (tPar n d) (fun v _ =>
      Nat.cast_le.mpr (card_image_le.trans (hQ v)))).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (by positivity)))


private lemma rounds {n d : ℕ} {L R : Type} [DecidableEq L] [DecidableEq R]
    (H : Finset (L × R)) (ℓ : L → Fin n) (r : R → Fin n) (π : Equiv.Perm (Fin n))
    (Fl : R → Prop) (good : FlagGood H ℓ r π d Fl)
    (deg : ∀ u, (H.filter fun p => p.1 = u).card ≤ d)
    (V : Finset R) (hV : V.card ≤ 2*n) (cover : ∀ p ∈ H, p.2 ∈ V)
    (ρ : TieRules L R (sPar n d)) (hρ : ρ.Valid ℓ r π (tPar n d))
    (k : ℕ) (E : Finset (L × R)) (sub : ∀ p ∈ E, p ∈ H ∧ ¬ Fl p.2)
    (o : Finset (L × R) × ℕ) (ho : o ∈ (passesPMF ℓ r π d ρ k E).support) :
    (E.card : ℝ) - o.1.card ≤ k * cost n d := by
  have nn : 0 ≤ cost n d := by unfold cost; positivity
  induction k generalizing E o with
  | zero =>
    rw [passesPMF,PMF.support_pure] at ho
    obtain rfl : o = (E,0) := ho
    simp
  | succ k ih =>
    rw [passesPMF,PMF.mem_support_bind_iff] at ho
    obtain ⟨p,hp,hq⟩ := ho
    rw [PMF.support_map] at hq
    obtain ⟨q,hq,rfl⟩ := hq
    have step : p.1 ⊆ E ∧ (E.card : ℝ) - p.1.card ≤ cost n d := by
      unfold passPMF at hp
      split at hp
      · rw [PMF.support_map] at hp
        obtain ⟨y,_,rfl⟩ := hp
        unfold passOutcome
        dsimp only
        split
        · refine ⟨sdiff_subset, ?_⟩
          have bound (S : Fin (sPar n d) → R) (τ : Equiv.Perm (Fin (sPar n d))) :
              (E.card : ℝ) - (E \ removalSet E ℓ r π S (ρ.Q E S τ)).card ≤ cost n d := by
            have inc : removalSet E ℓ r π S (ρ.Q E S τ) ⊆ E := by
              intro e he
              simp only [removalSet,mem_filter] at he
              exact he.1
            rw [card_sdiff_of_subset inc, Nat.cast_sub (card_le_card inc), sub_sub_cancel]
            exact deletions E H ℓ r π Fl good sub deg V hV cover S _ fun v =>
              ((hρ.1 E S τ v).2.1).le.trans (min_le_left _ _)
          exact bound _ _
        · exact ⟨Subset.refl _, by simpa using nn⟩
      · rw [PMF.support_pure] at hp
        obtain rfl : p = (E,0) := hp
        exact ⟨Subset.refl _, by simpa using nn⟩
    have recb := ih p.1 (fun e he => sub e (step.1 he)) q hq
    dsimp only
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith only [recb,step.2]


private lemma all_cost {n d f : ℕ} (hn : (2:ℝ) ≤ n) (hdn : d ≤ n)
    (hd : (2:ℝ)^24 * Real.logb 2 n ^ 2 < d) (hf : n*d ≤ 2*f) :
    (⌈Real.logb 2 n⌉₊ : ℝ) * cost n d ≤ (f:ℝ) / 3 := by
  let l := Real.logb 2 n
  have hl : 1 ≤ l := by
    unfold l Real.logb
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
      (by simpa using Real.log_le_log (by norm_num) hn)
  have hl0 : 0 < l := by linarith
  change (2:ℝ)^24 * l^2 < d at hd
  have hd0 : 0 < (d:ℝ) := lt_trans (by positivity) hd
  have hs : (sPar n d : ℝ) * d ≤ 300000 * n * l := by
    have h := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ (2:ℝ)^18 * n * l / d by positivity)).le hd0.le
    rw [add_mul,div_mul_cancel₀ _ hd0.ne',one_mul] at h
    have dn : (d:ℝ) ≤ n := by exact_mod_cast hdn
    unfold sPar
    change (⌈(2:ℝ)^18 * n * l / d⌉₊ : ℝ) * d ≤ _
    nlinarith only [h,dn,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n),
      show 0 ≤ (n:ℝ)*l by positivity]
  have ht : (tPar n d : ℝ) * l ≤ (d:ℝ) / 2048 := by
    have h := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ (d:ℝ)/(2^12*l) by positivity)).le hl0.le
    rw [add_mul,one_mul,show (d:ℝ)/(2^12*l)*l = d/4096 by field_simp; ring] at h
    change (⌈(d:ℝ)/(2^12*l)⌉₊ : ℝ) * l ≤ _
    nlinarith only [h, hd, hl, mul_le_mul_of_nonneg_right hl hl0.le]
  have hk : (⌈l⌉₊ : ℝ) ≤ 2*l := by linarith [Nat.ceil_lt_add_one hl0.le]
  have hnf : (n:ℝ)*d ≤ 2*f := by exact_mod_cast hf
  calc
    _ ≤ 2*l * cost n d := mul_le_mul_of_nonneg_right hk (by unfold cost; positivity)
    _ = ((sPar n d : ℝ)*d) * (d/(2097152*l)) + 4*n*((tPar n d : ℝ)*l) := by
      unfold cost
      change 2*l * (_ * (4 * (d:ℝ) / (2^24*l^2)) * _ + _) = _
      field_simp
      ring
    _ ≤ 300000*n*l * (d/(2097152*l)) + 4*n*((d:ℝ)/2048) :=
      add_le_add (mul_le_mul_of_nonneg_right hs (by positivity))
        (mul_le_mul_of_nonneg_left ht (by positivity))
    _ ≤ (f:ℝ) / 3 := by
      rw [show 300000*n*l * (d/(2097152*l)) = 300000*(n:ℝ)*d/2097152 by field_simp]
      linarith only [hnf, Nat.cast_nonneg (α := ℝ) f]



private lemma uniform_bind {A B : Type} [Fintype A] [Nonempty A]
    (P : A → Prop) (a : ℝ) (ha : a ≤ PunctSketch.coinProb P)
    (f : A → PMF B) (s : Set B) (b : ℝ≥0∞)
    (hb : ∀ x, P x → b ≤ (f x).toOuterMeasure s) :
    ENNReal.ofReal a * b ≤ ((PMF.uniformOfFintype A).bind f).toOuterMeasure s := by
  classical
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
  refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ha) b) ?_
  unfold PunctSketch.coinProb
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, div_eq_mul_inv, mul_assoc]
  calc
    _ = ∑ _x ∈ univ.filter P, (Fintype.card A : ℝ≥0∞)⁻¹ * b := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ univ.filter P, PMF.uniformOfFintype A x * (f x).toOuterMeasure s := by
      apply sum_le_sum
      intro x hx
      rw [PMF.uniformOfFintype_apply]
      exact mul_le_mul_right (hb x (mem_filter.mp hx).2) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => bot_le)


private lemma retained {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n)))
    (hFG : (↑F : Set (Sym2 (Fin n))) ⊆ G.edgeSet)
    (hf : (2 : ℝ) ^ 24 * n * Real.logb 2 n ^ 2 < F.card) (hn : (2:ℝ) ≤ n)
    (π σ : Equiv.Perm (Fin n)) (sp : Split F σ (dPar n F.card))
    (ρ : TieRules (Fin n × Fin n) (Fin n × Fin n) (sPar n (dPar n F.card)))
    (hρ : ρ.Valid Prod.fst Prod.fst π (tPar n (dPar n F.card)))
    (coarse : CoarseGood F π σ) (z : Fin (k0 n) → Hedges sp)
    (good : FlagGood (Hedges sp) Prod.fst Prod.fst π (dPar n F.card)
      (flagged (Hedges sp) Prod.fst Prod.fst π (k0 n) z))
    (o : Finset ((Fin n × Fin n) × (Fin n × Fin n)) × ℕ)
    (ho : o ∈ (passesPMF Prod.fst Prod.fst π (dPar n F.card) ρ ⌈Real.logb 2 n⌉₊
      (open Classical in (Hedges sp).filter fun p =>
        ¬ flagged (Hedges sp) Prod.fst Prod.fst π (k0 n) z p.2)).support) :
    (F.card : ℝ) - o.1.card ≤ F.card / 2 := by
  classical
  let d := dPar n F.card
  let H := Hedges sp
  let Fl := flagged H Prod.fst Prod.fst π (k0 n) z
  let V := copyVerts (fun v => ((orient F σ).filter fun q => q.2 = v).card) d
  obtain ⟨deg,_,hV,hdn,hd,_,hnd⟩ := claim_3_2 G F hFG hf σ sp
  have cover : ∀ p ∈ H, p.2 ∈ V := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (sp.rc_lt e he) (le_max_right _ _)⟩
  have loss := rounds H Prod.fst Prod.fst π Fl good (fun u => (deg u).1) V hV cover
    ρ hρ _ _ (fun _ he => mem_filter.mp he) o ho
  have hsum : ((H.filter fun p => Fl p.2).card : ℝ) +
      ((H.filter fun p => ¬ Fl p.2).card : ℝ) = F.card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := H) (fun p => Fl p.2)).trans
      (edges_card G hFG sp)
  have flag := claim_3_4 G F hFG hf π σ sp coarse z good
  have total := loss.trans (all_cost hn hdn hd hnd)
  linarith only [total,flag,hsum,Nat.cast_nonneg (α := ℝ) F.card]

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n)))
    (hFG : (↑F : Set (Sym2 (Fin n))) ⊆ G.edgeSet)
    (hf : (2 : ℝ) ^ 24 * n * Real.logb 2 n ^ 2 < F.card) (π : Equiv.Perm (Fin n)) (σr : (Fin (k0 n) → F) → Equiv.Perm (Fin n))
    (hσr : ∀ x i, AgreesOn π (σr x) (x i : Sym2 (Fin n)))
    (spr : (σ : Equiv.Perm (Fin n)) → Split F σ (dPar n F.card))
    (ρ : TieRules (Fin n × Fin n) (Fin n × Fin n) (sPar n (dPar n F.card)))
    (hρ : ρ.Valid Prod.fst Prod.fst π (tPar n (dPar n F.card))) :
    ENNReal.ofReal (1 - 2 / (n : ℝ) ^ 10) ≤ (phasePMF F π σr spr ρ).toOuterMeasure
      {o | (F.card : ℝ) - o.Hf.card ≤ F.card / 2} := by
  classical
  have edges : F.card ≤ n.choose 2 := by
    have sub : F ⊆ G.edgeFinset := fun _ he => SimpleGraph.mem_edgeFinset.mpr (hFG he)
    simpa using (card_le_card sub).trans (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))
  have pos : 0 < (F.card : ℝ) := lt_of_le_of_lt (by positivity) hf
  have hF : F.Nonempty := card_pos.mp (by exact_mod_cast pos)
  have hn : 2 ≤ n := by
    by_contra! h
    rw [Nat.choose_eq_zero_of_lt h] at edges
    exact (Nat.ne_of_gt (card_pos.mpr hF)) (by omega)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have he : (n:ℝ)^10 ≤ (2:ℝ)^(10*n) := by
    rw [Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le) _
  let a := 1 - 1 / (n:ℝ)^10
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
    (one_le_pow₀ (by linarith)))
  have hcoarse : a ≤ 1 - 1 / (2:ℝ)^(10*n) :=
    sub_le_sub_left (one_div_le_one_div_of_le (by positivity) he) _
  have lower : ENNReal.ofReal (1 - 2 / (n:ℝ)^10) ≤ ENNReal.ofReal a * ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_mul ha]
    apply ENNReal.ofReal_le_ofReal
    unfold a
    rw [show 2 / (n:ℝ)^10 = 2 * (1 / (n:ℝ)^10) by ring]
    linarith only [sq_nonneg (1 / (n:ℝ)^10)]
  let _ : Nonempty F := hF.to_subtype
  unfold phasePMF
  rw [dif_pos hF]
  refine lower.trans (uniform_bind _ a (hcoarse.trans (claim_3_1 G F hFG hf π)) _ _ _ ?_)
  intro x hx
  have hH : (Hedges (spr (σr x))).Nonempty := by
    rw [← card_pos,edges_card G hFG]
    exact card_pos.mpr hF
  let _ : Nonempty (Hedges (spr (σr x))) := hH.to_subtype
  rw [dif_pos hH]
  refine le_trans (le_of_eq (mul_one _).symm)
    (uniform_bind _ _ (claim_3_3 G F hFG hf π _ (spr (σr x))) _ _ 1 ?_)
  intro z hz
  rw [PMF.toOuterMeasure_map_apply]
  apply le_of_eq
  symm
  apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
  intro o ho
  exact retained G F hFG hf hn2 π _ (spr (σr x)) ρ hρ (hx _ (hσr x)) z hz o ho



