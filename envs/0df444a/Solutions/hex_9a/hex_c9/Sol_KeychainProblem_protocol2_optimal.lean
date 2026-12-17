-- Prove2me | solution 1 for KeychainProblem.protocol2_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:40:19.874337+00:00
-- url     : https://prove2.me/submissions/d90cd83b-46b7-45d4-ab2b-108f75461f85

import Definitions.hex_81.hex_92.Def_KeychainProblem_Scenarios

namespace KCPolicy
open KeychainProblem
variable {n : ℕ}
abbrev Node (n : ℕ) := Hist n × Finset (Fin n)
abbrev Act (n : ℕ) := Option (Fin n)

private theorem mass {α : Type} [Fintype α] (p : PMF α) : ∑ i, (p i).toReal = 1 := by
  have ht := p.tsum_coe
  rw [tsum_fintype] at ht
  rw [← ENNReal.toReal_sum (fun i _ => p.apply_ne_top i), ht, ENNReal.toReal_one]

noncomputable def fixAt (π : KPolicy n) (u : Node n) (a : Act n) : KPolicy n :=
  fun h C => if (h,C) = u then PMF.pure a else π h C

private theorem after_fix (π : KPolicy n) (u : Node n) (a : Act n) (K : Finset (Fin n))
    (cs : List (Finset (Fin n))) (h : Hist n) (hh : u.1.length < h.length) :
    runReward (fixAt π u a) K cs h = runReward π K cs h := by
  induction cs generalizing h with
  | nil => rfl
  | cons C cs ih =>
    have hn : (h,C) ≠ u := fun e => (Nat.ne_of_lt hh) (congrArg (fun x : Node n => x.1.length) e.symm)
    simp only [runReward, fixAt, if_neg hn]
    apply Finset.sum_congr rfl
    intro b _
    rw [ih _ (by simp; omega)]


theorem affine (π : KPolicy n) (u : Node n) (K : Finset (Fin n))
    (cs : List (Finset (Fin n))) (h : Hist n) :
    runReward π K cs h = ∑ a, (π u.1 u.2 a).toReal * runReward (fixAt π u a) K cs h := by
  induction cs generalizing h with
  | nil => simp [runReward]
  | cons C cs ih =>
    by_cases eq : (h,C) = u
    · subst u
      rw [runReward]
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      rw [runReward]
      rw [show fixAt π (h,C) a h C = PMF.pure a from if_pos rfl]
      simp only [PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
        ENNReal.toReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      rw [after_fix _ _ _ _ _ _ (by simp)]
    · conv_rhs => enter [2,a,2]; rw [runReward]
      simp only [fixAt, if_neg eq]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, runReward]
      apply Finset.sum_congr rfl
      intro b _
      calc
        _ = (π h C b).toReal * ((if hit K b then 1 else 0) * (∑ a, (π u.1 u.2 a).toReal) +
            ∑ a, (π u.1 u.2 a).toReal * runReward (fixAt π u a) K cs (h ++ [(C,b,hit K b)])) := by
              rw [mass, mul_one, ← ih]
        _ = _ := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring

private theorem fix_valid {π : KPolicy n} (hv : π.Valid) (u : Node n) (a : Act n)
    (ha : π u.1 u.2 a ≠ 0) : (fixAt π u a).Valid := by
  rintro h C k hk
  by_cases eq : (h,C) = u
  · subst u
    have e : some k = a := by simpa [fixAt, PMF.pure_apply] using hk
    exact hv h C k (e ▸ ha)
  · exact hv h C k (by simpa [fixAt,eq] using hk)

theorem purify (F : KPolicy n → ℝ)
    (hF : ∀ π u, F π = ∑ a, (π u.1 u.2 a).toReal * F (fixAt π u a))
    (D : Finset (Node n)) (π : KPolicy n) (hv : π.Valid) :
    ∃ η : KPolicy n, η.Valid ∧ F π ≤ F η ∧
      ∀ u ∈ D, ∃ a, η u.1 u.2 = PMF.pure a := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨π,hv,le_rfl,by simp⟩
  | @insert u D hu ih =>
    obtain ⟨η,hη,hbetter,hd⟩ := ih
    let p := η u.1 u.2
    let S := Finset.univ.filter (fun a => p a ≠ 0)
    obtain ⟨b,hb⟩ := p.support_nonempty
    have hS : S.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨by simp,hb⟩⟩
    obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image S (fun a => F (fixAt η u a)) hS
    refine ⟨fixAt η u a,fix_valid hη u a (Finset.mem_filter.mp ha).2,hbetter.trans ?_,?_⟩
    · calc
        F η = _ := hF η u
        _ ≤ ∑ b, (p b).toReal * F (fixAt η u a) := by
          apply Finset.sum_le_sum
          intro b _
          by_cases h : p b = 0
          · change (p b).toReal * _ ≤ _
            simp [h]
          · exact mul_le_mul_of_nonneg_left (hmax _ (Finset.mem_filter.mpr ⟨by simp,h⟩))
              ENNReal.toReal_nonneg
        _ = _ := by rw [← Finset.sum_mul, mass, one_mul]
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | h
      · exact ⟨a,by simp [fixAt]⟩
      · have ne : v ≠ u := fun e => hu (e ▸ h)
        simpa [fixAt,ne] using hd v h

private theorem locality (D : Finset (Node n)) (H : ℕ)
    (hD : ∀ h C, h.length < H → (h,C) ∈ D)
    (π η : KPolicy n) (he : ∀ u ∈ D, π u.1 u.2 = η u.1 u.2)
    (K : Finset (Fin n)) (cs : List (Finset (Fin n))) (h : Hist n)
    (hH : h.length + cs.length ≤ H) : runReward π K cs h = runReward η K cs h := by
  induction cs generalizing h with
  | nil => rfl
  | cons C cs ih =>
    simp only [List.length_cons] at hH
    simp only [runReward,he (h,C) (hD h C (by omega))]
    apply Finset.sum_congr rfl
    intro b _
    rw [ih _ (by simp; omega)]

theorem deterministic_optimum {ι : Type} [Fintype ι] (K : ι → Finset (Fin n))
    (cs : ι → List (Finset (Fin n))) (p : ι → ℝ) :
    ∃ η : KPolicy n, η.Valid ∧ η.Deterministic ∧ ∀ π : KPolicy n, π.Valid →
      ∑ i, p i * runReward π (K i) (cs i) [] ≤ ∑ i, p i * runReward η (K i) (cs i) [] := by
  classical
  let F := fun (π : KPolicy n) => ∑ i, p i * runReward π (K i) (cs i) []
  let H := Finset.univ.sup fun i => (cs i).length
  let D : Finset (Node n) := (List.finite_length_lt _ H).toFinset ×ˢ Finset.univ
  have hD (h : Hist n) (C : Finset (Fin n)) (ht : h.length < H) : (h,C) ∈ D := by simpa [D] using ht
  let encode := fun (f : D → Act n) (h : Hist n) (C : Finset (Fin n)) =>
    if e : (h,C) ∈ D then f ⟨(h,C),e⟩ else none
  let pol := fun (f : D → Act n) => (fun h C => PMF.pure (encode f h C) : KPolicy n)
  let V := Finset.univ.filter fun f => KPolicy.Valid (pol f)
  have hV : V.Nonempty := by
    refine ⟨fun _ => none, Finset.mem_filter.mpr ⟨by simp,?_⟩⟩
    intro h C k hk
    simp [pol,encode,PMF.pure_apply] at hk
  obtain ⟨f,hf,hm⟩ := Finset.exists_max_image V (fun f => F (pol f)) hV
  refine ⟨pol f,(Finset.mem_filter.mp hf).2,fun h C => ⟨_,rfl⟩,?_⟩
  intro π hv
  have hF (η : KPolicy n) (u : Node n) :
      F η = ∑ a, (η u.1 u.2 a).toReal * F (fixAt η u a) := by
    unfold F
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [affine η u (K i) (cs i) [], Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨η,hη,hval,hd⟩ := purify F hF D π hv
  choose g hg using fun v : D => hd v.1 v.2
  have agree (v : Node n) (hv : v ∈ D) : η v.1 v.2 = pol g v.1 v.2 := by
    simpa [pol,encode,hv] using hg ⟨v,hv⟩
  have legal : KPolicy.Valid (pol g) := by
    intro h C k hk
    by_cases hh : (h,C) ∈ D
    · exact hη h C k (by rwa [agree (h,C) hh])
    · simp [pol,encode,hh,PMF.pure_apply] at hk
  have eq : F η = F (pol g) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [locality D H hD η (pol g) agree _ _ _ (by simpa [H] using
      (Finset.le_sup (s := Finset.univ) (f := fun j => (cs j).length) (Finset.mem_univ i)))]
  exact hval.trans (eq.le.trans (hm g (Finset.mem_filter.mpr ⟨by simp,legal⟩)))
end KCPolicy


namespace KCExploit
open KeychainProblem
variable {n : ℕ}

private theorem pure_step {π : KPolicy n} {h : Hist n} {C : Finset (Fin n)} {a : Option (Fin n)}
    (ha : π h C = PMF.pure a) (K : Finset (Fin n)) (cs : List (Finset (Fin n))) :
    runReward π K (C::cs) h = (if hit K a then 1 else 0) + runReward π K cs (h ++ [(C,a,hit K a)]) := by
  rw [runReward,ha]
  simp only [PMF.pure_apply,apply_ite ENNReal.toReal,ENNReal.toReal_one,ENNReal.toReal_zero,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem identified_step (h : Hist n) (C : Finset (Fin n)) (a : Option (Fin n)) (b : Bool) :
    identified (h ++ [(C,a,b)]) = identified h ∪ (if b then a.toFinset else ∅) := by
  ext k
  cases a <;> cases b <;> simp [identified,exists_or,or_comm]

private def occ (k : Fin n) (cs : List (Finset (Fin n))) : ℝ :=
  ((cs.filter (fun C => decide (k ∈ C))).length : ℝ)

private theorem occ_cons (k : Fin n) (C : Finset (Fin n)) (cs : List (Finset (Fin n))) :
    occ k (C::cs) = (if k ∈ C then 1 else 0) + occ k cs := by
  by_cases e : k ∈ C <;> simp [occ,e,add_comm]

theorem protocol_props (σ : List (Finset (Fin n)) → Option (Fin n)) :
    (protocol2 σ).Valid ∧ (protocol2 σ).Deterministic ∧ (protocol2 σ).Exploitative := by
  classical
  have hp (h : Hist n) (C : Finset (Fin n)) :
      ∃ a, protocol2 σ h C = PMF.pure a ∧ (∀ k, a = some k → k ∈ C) ∧
        ((identified h ∩ C).Nonempty → ∃ k ∈ identified h ∩ C, a = some k) := by
    unfold protocol2
    split
    · split
      · rename_i e
        exact ⟨_,rfl,fun _ h => Option.some.inj h ▸ (Finset.mem_inter.mp (Finset.min'_mem _ e)).2,
          fun _ => ⟨_,Finset.min'_mem _ e,rfl⟩⟩
      · exact ⟨_,rfl,by simp,by intro ht; contradiction⟩
    · rename_i e
      have hn : ¬ (identified h ∩ C).Nonempty := fun t => e (t.mono Finset.inter_subset_left)
      cases hs : σ (h.map (fun e => e.1) ++ [C]) with
      | none => exact ⟨_,rfl,by simp,by intro ht; contradiction⟩
      | some k =>
        simp only at *
        by_cases hk : k ∈ C
        · simp only [hk,if_true]
          exact ⟨_,rfl,fun _ h => Option.some.inj h ▸ hk,by intro ht; contradiction⟩
        · simp only [hk,if_false]
          exact ⟨_,rfl,by simp,by intro ht; contradiction⟩
  refine ⟨?_,fun h C => ⟨_,(hp h C).choose_spec.1⟩,?_⟩
  · intro h C k hk
    obtain ⟨a,e,hl,_⟩ := hp h C
    rw [e] at hk
    exact hl k (by simpa [PMF.pure_apply,eq_comm] using hk)
  · intro h C hi b hb
    obtain ⟨a,e,_,hl⟩ := hp h C
    rw [e] at hb
    obtain ⟨k,hk,ha⟩ := hl hi
    exact ⟨k,hk,(show b = a by simpa [PMF.pure_apply] using hb).trans ha⟩

private theorem upper {π : KPolicy n} (hv : π.Valid) (k : Fin n) (cs : List (Finset (Fin n)))
    (h : Hist n) : runReward π {k} cs h ≤ occ k cs := by
  induction cs generalizing h with
  | nil => simp [runReward,occ]
  | cons C cs ih =>
    rw [runReward,occ_cons]
    let p := π h C
    have ht := p.tsum_coe
    rw [tsum_fintype] at ht
    have mass : ∑ a, (p a).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a),ht,ENNReal.toReal_one]
    calc
      _ ≤ ∑ a, (p a).toReal * ((if k ∈ C then 1 else 0) + occ k cs) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : p a = 0
        · change (p a).toReal * _ ≤ _
          simp [ha]
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        refine add_le_add ?_ (ih _)
        cases a with
        | none => simp [hit]; positivity
        | some j =>
          by_cases he : j = k
          · subst j; simp [hit,hv h C k ha]
          · simp [hit,he]; positivity
      _ = _ := by rw [← Finset.sum_mul,mass,one_mul]

private theorem known (σ : List (Finset (Fin n)) → Option (Fin n)) (k : Fin n)
    (cs : List (Finset (Fin n))) (h : Hist n) (e : identified h = {k}) :
    runReward (protocol2 σ) {k} cs h = occ k cs := by
  induction cs generalizing h with
  | nil => simp [runReward,occ]
  | cons C cs ih =>
    rw [occ_cons]
    by_cases hk : k ∈ C
    · have ha : protocol2 σ h C = PMF.pure (some k) := by simp [protocol2,e,hk]
      rw [pure_step ha]
      simp only [hit,Finset.mem_singleton,decide_true,if_true,hk]
      rw [ih _ (by simp [identified_step,e])]
    · have ha : protocol2 σ h C = PMF.pure none := by simp [protocol2,e,hk]
      rw [pure_step ha]
      simp only [hit,Bool.false_eq_true,if_false,hk]
      rw [ih _ (by simp [identified_step,e])]

abbrev Choice (n : ℕ) := Hist n → Finset (Fin n) → Option (Fin n)

private def miss (g : Choice n) (cs : List (Finset (Fin n))) : Hist n :=
  cs.foldl (fun h C => h ++ [(C,g h C,false)]) []

private theorem miss_snoc (g : Choice n) (cs : List (Finset (Fin n))) (C : Finset (Fin n)) :
    miss g (cs ++ [C]) = miss g cs ++ [(C,g (miss g cs) C,false)] := by simp [miss]

private theorem miss_info (g : Choice n) (cs : List (Finset (Fin n))) :
    (miss g cs).map Prod.fst = cs ∧ identified (miss g cs) = ∅ := by
  induction cs using List.reverseRecOn with
  | nil => simp [miss,identified]
  | append_singleton cs C ih => simp [miss_snoc,ih.1,identified_step,ih.2]

def tableChoice (g : Choice n) (cs : List (Finset (Fin n))) : Option (Fin n) :=
  g (miss g cs.dropLast) (cs.getLastD ∅)

theorem dominates {π : KPolicy n} (hv : π.Valid) (g : Choice n) (hg : ∀ h C, π h C = PMF.pure (g h C))
    (k : Fin n) (cs pre : List (Finset (Fin n))) :
    runReward π {k} cs (miss g pre) ≤ runReward (protocol2 (tableChoice g)) {k} cs (miss g pre) := by
  induction cs generalizing pre with
  | nil => rfl
  | cons C cs ih =>
    let h := miss g pre
    have hinfo := miss_info g pre
    have hplay : protocol2 (tableChoice g) h C = PMF.pure (g h C) := by
      simp only [h,protocol2,hinfo.1,hinfo.2,Finset.not_nonempty_empty,if_false,tableChoice,
        List.dropLast_concat,List.getLastD_concat]
      cases e : g (miss g pre) C with
      | none => rfl
      | some j =>
        have hj := hv (miss g pre) C j (by rw [hg,e]; simp [PMF.pure_apply])
        simp [hj]
    rw [pure_step (hg _ _),pure_step hplay]
    dsimp only [h]
    apply add_le_add (le_refl _)
    cases e : hit {k} (g (miss g pre) C) with
    | false =>
      simpa only [miss_snoc] using ih (pre ++ [C])
    | true =>
      have eq : g (miss g pre) C = some k := by
        cases ha : g (miss g pre) C <;> simp_all [hit]
      rw [known _ k _ _ (by simp [identified_step,hinfo.2,eq])]
      exact upper hv _ _ _

end KCExploit

open KeychainProblem

theorem solution {n : ℕ} {ι : Type} [Fintype ι]
    (k : ι → Fin n) (cs : ι → List (Finset (Fin n))) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ σ : List (Finset (Fin n)) → Option (Fin n),
      (protocol2 σ).Valid ∧ (protocol2 σ).Deterministic ∧ (protocol2 σ).Exploitative ∧
      ∀ π : KPolicy n, π.Valid →
        ∑ i, p i * runReward π {k i} (cs i) [] ≤
        ∑ i, p i * runReward (protocol2 σ) {k i} (cs i) []  := by
  classical
  obtain ⟨η,hv,hd,hm⟩ := KCPolicy.deterministic_optimum (fun i => {k i}) cs p
  choose g hg using hd
  obtain ⟨hl,hdet,hex⟩ := KCExploit.protocol_props (KCExploit.tableChoice g)
  refine ⟨_,hl,hdet,hex,fun π hπ => (hm π hπ).trans ?_⟩
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (KCExploit.dominates hv g hg (k i) (cs i) []) (hp i)
