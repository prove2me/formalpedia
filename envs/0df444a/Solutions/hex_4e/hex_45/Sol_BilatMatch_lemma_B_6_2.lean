-- Prove2me | solution 2 for BilatMatch.lemma_B_6
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T14:04:37.16455+00:00
-- url     : https://prove2.me/submissions/8ebaa941-a45f-4400-96a7-616a803c8700

import Mathlib
import Definitions.hex_76.hex_10.Def_BilatMatch_rounding
import Definitions.hex_f7.hex_06.Def_BilatMatch_FB
import Definitions.hex_08.hex_d3.Def_BilatMatch_ValphaOn
import Definitions.hex_8f.hex_3f.Def_BilatMatch_bilateral

section
open MeasureTheory ProbabilityTheory

namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

noncomputable def bm6_condMarket (I : Market B S) (E : B ⊕ S → Set ℝ) : Market B S :=
  I.withLaws (fun u => ProbabilityTheory.cond (I.law u) (E u))

noncomputable def bm6_activeMass (I : Market B S) (E : B ⊕ S → Set ℝ) : ENNReal :=
  (∏ i : B, I.buyerLaw i (E (.inl i))) * (∏ j : S, I.sellerLaw j (E (.inr j)))

theorem bm6_cond_valid (I : Market B S) (hI : I.IsValid) (E : B ⊕ S → Set ℝ)
    (hp : ∀ u, I.law u (E u) ≠ 0) : (bm6_condMarket I E).IsValid := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  refine ⟨hI.family_matching,hI.family_nonempty,hI.family_downward,fun i => ?_,fun j => ?_⟩
  · exact cond_isProbabilityMeasure (μ := I.buyerLaw i) (hp (.inl i))
  · exact cond_isProbabilityMeasure (μ := I.sellerLaw j) (hp (.inr j))

theorem bm6_cond_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (E : ι → Set ℝ) (hE : ∀ i, μ i (E i) ≠ 0) :
    (Measure.infinitePi μ).restrict (Set.univ.pi E) =
      (∏ i, μ i (E i)) • Measure.infinitePi (fun i => ProbabilityTheory.cond (μ i) (E i)) := by
  let : ∀ i, IsProbabilityMeasure (ProbabilityTheory.cond (μ i) (E i)) := fun i => cond_isProbabilityMeasure (hE i)
  rw [Measure.infinitePi_eq_pi,Measure.infinitePi_eq_pi,Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro f hf
  rw [Measure.smul_apply,smul_eq_mul, Measure.pi_pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul,← mul_assoc,
    ENNReal.mul_inv_cancel (hE i) (measure_ne_top (μ i) (E i)),one_mul]

theorem bm6_cond_profile (I : Market B S) (hI : I.IsValid) (E : B ⊕ S → Set ℝ)
    (hp : ∀ u, I.law u (E u) ≠ 0) :
    (typeMeasure I).restrict (domainProfiles E) =
      (bm6_activeMass I E) • typeMeasure (bm6_condMarket I E) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  have hJ := bm6_cond_valid I hI E hp
  let : ∀ i, IsProbabilityMeasure ((bm6_condMarket I E).buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure ((bm6_condMarket I E).sellerLaw j) := hJ.sellerLaw_prob
  have hset : domainProfiles E =
      (Set.univ.pi (fun i => E (.inl i))) ×ˢ (Set.univ.pi (fun j => E (.inr j))) := by
    ext θ
    simp [domainProfiles]
  unfold typeMeasure
  rw [hset,← Measure.prod_restrict]
  rw [bm6_cond_pi I.buyerLaw (fun i => E (.inl i)) (fun i => hp (.inl i)),
    bm6_cond_pi I.sellerLaw (fun j => E (.inr j)) (fun j => hp (.inr j))]
  change ((_ : ENNReal) • Measure.infinitePi (bm6_condMarket I E).buyerLaw).prod
    ((_ : ENNReal) • Measure.infinitePi (bm6_condMarket I E).sellerLaw) = _
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  rfl
end BilatMatch
end

section
open MeasureTheory

namespace BilatMatch
variable {B S : Type*}

/-- Push each independent prior forward under its own reporting map. -/
noncomputable def bmMapped (I : Market B S) (f : B → ℝ → ℝ) (g : S → ℝ → ℝ) : Market B S :=
  { I with buyerLaw := fun i => (I.buyerLaw i).map (f i), sellerLaw := fun j => (I.sellerLaw j).map (g j) }

def bmMapProfile (f : B → ℝ → ℝ) (g : S → ℝ → ℝ) (θ : Profile B S) : Profile B S :=
  (fun i => f i (θ.1 i), fun j => g j (θ.2 j))

theorem bm_map_preserving (I : Market B S) (hI : I.IsValid) (f : B → ℝ → ℝ) (g : S → ℝ → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ j, Measurable (g j)) :
    MeasurePreserving (bmMapProfile f g) (typeMeasure I) (typeMeasure (bmMapped I f g)) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  have hb : MeasurePreserving (fun (x : B → ℝ) i => f i (x i))
      (Measure.infinitePi I.buyerLaw) (Measure.infinitePi fun i => (I.buyerLaw i).map (f i)) :=
    ⟨measurable_pi_lambda _ fun i => (hf i).comp (measurable_pi_apply i),
      Measure.infinitePi_map_pi I.buyerLaw hf⟩
  have hs : MeasurePreserving (fun (x : S → ℝ) j => g j (x j))
      (Measure.infinitePi I.sellerLaw) (Measure.infinitePi fun j => (I.sellerLaw j).map (g j)) :=
    ⟨measurable_pi_lambda _ fun j => (hg j).comp (measurable_pi_apply j),
      Measure.infinitePi_map_pi I.sellerLaw hg⟩
  exact hb.prod hs
end BilatMatch
end

section
open MeasureTheory ProbabilityTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

open Classical in
private theorem bm6_update_mapB (I : Market B S) (hI : I.IsValid)
    (i : B) (r : ℝ) : (typeMeasure I).map (fun θ => updateBuyer θ i r) =
      (Measure.infinitePi (fun j => if j = i then Measure.dirac r else I.buyerLaw j)).prod
        (Measure.infinitePi I.sellerLaw) := by
  classical
  let f (j : B) (x : ℝ) := if j = i then r else x
  let g (_ : S) := id (α := ℝ)
  have hf (j) : Measurable (f j) := by by_cases h : j = i <;> simp [f,h] <;> fun_prop
  have hg (j) : Measurable (g j) := measurable_id
  have hm := (bm_map_preserving I hI f g hf hg).map_eq
  convert hm using 1
  · congr 1; funext θ; apply Prod.ext
    · funext j; simp [updateBuyer, Function.update_apply, bmMapProfile, f]
    · rfl
  · let : ∀ k, IsProbabilityMeasure (I.buyerLaw k) := hI.buyerLaw_prob
    change _ = (Measure.infinitePi (fun j => (I.buyerLaw j).map (f j))).prod
      (Measure.infinitePi fun j => (I.sellerLaw j).map (g j))
    congr 2
    · funext j
      by_cases e : j = i
      · simp [f,e, Measure.map_const]
      · simpa [f,e] using (Measure.map_id (μ := I.buyerLaw j)).symm
    · funext j; exact Measure.map_id.symm

open Classical in
private theorem bm6_update_mapS (I : Market B S) (hI : I.IsValid)
    (j : S) (r : ℝ) : (typeMeasure I).map (fun θ => updateSeller θ j r) =
      (Measure.infinitePi I.buyerLaw).prod
        (Measure.infinitePi (fun k => if k = j then Measure.dirac r else I.sellerLaw k)) := by
  classical
  let f (_ : B) := id (α := ℝ)
  let g (k : S) (x : ℝ) := if k = j then r else x
  have hf (i) : Measurable (f i) := measurable_id
  have hg (k) : Measurable (g k) := by by_cases h : k = j <;> simp [g,h] <;> fun_prop
  have hm := (bm_map_preserving I hI f g hf hg).map_eq
  convert hm using 1
  · congr 1; funext θ; apply Prod.ext
    · rfl
    · funext k; simp [updateSeller,Function.update_apply,bmMapProfile,g]
  · let : ∀ k, IsProbabilityMeasure (I.sellerLaw k) := hI.sellerLaw_prob
    change _ = (Measure.infinitePi (fun i => (I.buyerLaw i).map (f i))).prod
      (Measure.infinitePi fun k => (I.sellerLaw k).map (g k))
    congr 2
    · funext i; exact Measure.map_id.symm
    · funext k; by_cases e : k = j
      · simp [g,e,Measure.map_const]
      · simpa [g,e] using (Measure.map_id (μ := I.sellerLaw k)).symm

open Classical in
def bm6_omit (E : B ⊕ S → Set ℝ) (u : B ⊕ S) (v : B ⊕ S) : Set ℝ :=
  if v = u then Set.univ else E v

theorem bm6_gateB (I : Market B S) (hI : I.IsValid) (E : B ⊕ S → Set ℝ) (hp : ∀ u, I.law u (E u) ≠ 0)
    (i : B) (r : ℝ) (f : Profile B S → ℝ) (hf : Measurable f)
    (hz : ∀ θ ∉ domainProfiles E, f θ = 0) :
    (∫ θ, f (updateBuyer θ i r) ∂typeMeasure I) =
      (bm6_activeMass I (bm6_omit E (.inl i))).toReal *
      ∫ θ, f (updateBuyer θ i r) ∂typeMeasure (bm6_condMarket I E) := by
  classical
  let E' := bm6_omit E (.inl i)
  let : ∀ k, IsProbabilityMeasure (I.buyerLaw k) := hI.buyerLaw_prob
  have hp' (u) : I.law u (E' u) ≠ 0 := by
    by_cases h : u = .inl i
    · subst u; simp [E',bm6_omit,Market.law]
    · simpa [E',bm6_omit,h] using hp u
  have hr : ∀ θ ∉ domainProfiles E', f (updateBuyer θ i r) = 0 := by
    intro θ h
    apply hz
    intro hh
    apply h
    constructor
    · intro k
      by_cases hk : k = i
      · subst k; simp [E',bm6_omit]
      · simpa [E',bm6_omit,updateBuyer,Function.update_of_ne hk,hk] using hh.1 k
    · intro j; simpa [E',bm6_omit,updateBuyer] using hh.2 j
  have hm : Measurable (fun θ : Profile B S => updateBuyer θ i r) := by unfold updateBuyer; fun_prop
  have hmap : (typeMeasure (bm6_condMarket I E')).map (fun θ => updateBuyer θ i r) =
      (typeMeasure (bm6_condMarket I E)).map (fun θ => updateBuyer θ i r) := by
    rw [bm6_update_mapB _ (bm6_cond_valid I hI E' hp'), bm6_update_mapB _ (bm6_cond_valid I hI E hp)]
    have hb : (fun k => if k = i then Measure.dirac r else (bm6_condMarket I E').buyerLaw k) =
        (fun k => if k = i then Measure.dirac r else (bm6_condMarket I E).buyerLaw k) := by
      funext k; by_cases hk : k = i <;> simp [hk,bm6_condMarket,Market.withLaws,E',bm6_omit]
    have hs : (bm6_condMarket I E').sellerLaw = (bm6_condMarket I E).sellerLaw := by
      funext j; simp [bm6_condMarket,Market.withLaws,E',bm6_omit]
    rw [hb,hs]
  have heq : (∫ θ, f (updateBuyer θ i r) ∂typeMeasure (bm6_condMarket I E')) =
      ∫ θ, f (updateBuyer θ i r) ∂typeMeasure (bm6_condMarket I E) := by
    calc
      _ = ∫ θ, f θ ∂(typeMeasure (bm6_condMarket I E')).map (fun z => updateBuyer z i r) :=
        (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [hmap,integral_map hm.aemeasurable hf.aestronglyMeasurable]
  calc
    _ = ∫ θ in domainProfiles E', f (updateBuyer θ i r) ∂typeMeasure I :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hr).symm
    _ = _ := by rw [bm6_cond_profile I hI E' hp',integral_smul_measure]; exact congrArg (_ * ·) heq

theorem bm6_gateS (I : Market B S) (hI : I.IsValid) (E : B ⊕ S → Set ℝ) (hp : ∀ u, I.law u (E u) ≠ 0)
    (i : S) (r : ℝ) (f : Profile B S → ℝ) (hf : Measurable f)
    (hz : ∀ θ ∉ domainProfiles E, f θ = 0) :
    (∫ θ, f (updateSeller θ i r) ∂typeMeasure I) =
      (bm6_activeMass I (bm6_omit E (.inr i))).toReal *
      ∫ θ, f (updateSeller θ i r) ∂typeMeasure (bm6_condMarket I E) := by
  classical
  let E' := bm6_omit E (.inr i)
  let : ∀ k, IsProbabilityMeasure (I.sellerLaw k) := hI.sellerLaw_prob
  have hp' (u) : I.law u (E' u) ≠ 0 := by
    by_cases h : u = .inr i
    · subst u; simp [E',bm6_omit,Market.law]
    · simpa [E',bm6_omit,h] using hp u
  have hr : ∀ θ ∉ domainProfiles E', f (updateSeller θ i r) = 0 := by
    intro θ h
    apply hz
    intro hh
    apply h
    constructor
    · intro j; simpa [E',bm6_omit,updateSeller] using hh.1 j
    · intro k
      by_cases hk : k = i
      · subst k; simp [E',bm6_omit]
      · simpa [E',bm6_omit,updateSeller,Function.update_of_ne hk,hk] using hh.2 k
  have hm : Measurable (fun θ : Profile B S => updateSeller θ i r) := by unfold updateSeller; fun_prop
  have hmap : (typeMeasure (bm6_condMarket I E')).map (fun θ => updateSeller θ i r) =
      (typeMeasure (bm6_condMarket I E)).map (fun θ => updateSeller θ i r) := by
    rw [bm6_update_mapS _ (bm6_cond_valid I hI E' hp'), bm6_update_mapS _ (bm6_cond_valid I hI E hp)]
    have hb : (fun k => if k = i then Measure.dirac r else (bm6_condMarket I E').sellerLaw k) =
        (fun k => if k = i then Measure.dirac r else (bm6_condMarket I E).sellerLaw k) := by
      funext k; by_cases hk : k = i <;> simp [hk,bm6_condMarket,Market.withLaws,E',bm6_omit]
    have hs : (bm6_condMarket I E').buyerLaw = (bm6_condMarket I E).buyerLaw := by
      funext j; simp [bm6_condMarket,Market.withLaws,E',bm6_omit]
    rw [hb,hs]
  have heq : (∫ θ, f (updateSeller θ i r) ∂typeMeasure (bm6_condMarket I E')) =
      ∫ θ, f (updateSeller θ i r) ∂typeMeasure (bm6_condMarket I E) := by
    calc
      _ = ∫ θ, f θ ∂(typeMeasure (bm6_condMarket I E')).map (fun z => updateSeller z i r) :=
        (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [hmap,integral_map hm.aemeasurable hf.aestronglyMeasurable]
  calc
    _ = ∫ θ in domainProfiles E', f (updateSeller θ i r) ∂typeMeasure I :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hr).symm
    _ = _ := by rw [bm6_cond_profile I hI E' hp',integral_smul_measure]; exact congrArg (_ * ·) heq

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

variable {B S : Type*} [Fintype B] [Fintype S]

/-- A choice of active real reports and a report translation for every agent. -/
structure ReportTranslation (B S : Type*) where
  f : B → ℝ → ℝ
  g : S → ℝ → ℝ
  mf : ∀ i, Measurable (f i)
  mg : ∀ j, Measurable (g j)
  P : B → Set ℝ
  Q : S → Set ℝ
  mP : ∀ i, MeasurableSet (P i)
  mQ : ∀ j, MeasurableSet (Q j)

namespace ReportTranslation
variable (T : ReportTranslation B S)

def active : Set (Profile B S) := fun θ => (∀ i, θ.1 i ∈ T.P i) ∧ ∀ j, θ.2 j ∈ T.Q j

theorem active_meas : MeasurableSet T.active := by
  change MeasurableSet ({θ : Profile B S | ∀ i, θ.1 i ∈ T.P i} ∩ {θ | ∀ j, θ.2 j ∈ T.Q j})
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => (T.mP i).preimage ((measurable_pi_apply i).comp measurable_fst))
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun j => (T.mQ j).preimage ((measurable_pi_apply j).comp measurable_snd))

omit [Fintype B] [Fintype S] in
theorem profile_meas : Measurable (bmMapProfile T.f T.g) := by
  unfold bmMapProfile
  exact (measurable_pi_lambda _ (fun i => (T.mf i).comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
    (measurable_pi_lambda _ (fun j => (T.mg j).comp ((measurable_pi_apply j).comp measurable_snd)))

omit [Fintype B] [Fintype S] in
private theorem empty_mem {I : Market B S} (hI : I.IsValid) : (∅ : Set (B × S)) ∈ I.family := by
  obtain ⟨M, hM⟩ := hI.family_nonempty
  exact hI.family_downward M hM _ (Set.empty_subset _)

open Classical in
noncomputable def lift (I J : Market B S) (hI : I.IsValid) (hF : J.family = I.family)
    (A : Mechanism J) : Mechanism I where
  alloc := fun θ ω => if θ ∈ T.active then A.alloc (bmMapProfile T.f T.g θ) ω else ∅
  alloc_mem := by
    intro θ ω
    split_ifs
    · exact hF ▸ A.alloc_mem _ _
    · exact empty_mem hI
  alloc_meas := by
    intro e
    have h := (A.alloc_meas e).preimage ((T.profile_meas.comp measurable_fst).prodMk measurable_snd)
    have hact : MeasurableSet {p : Profile B S × unitInterval | p.1 ∈ T.active} := T.active_meas.preimage measurable_fst
    convert hact.inter h using 1
    ext ⟨θ,ω⟩
    by_cases ht : θ ∈ T.active <;> simp [ht]
  pay := fun θ u => if θ ∈ T.active then A.pay (bmMapProfile T.f T.g θ) u else 0
  pay_meas := fun u => Measurable.ite T.active_meas ((A.pay_meas u).comp T.profile_meas) measurable_const

variable {I J : Market B S} (hI : I.IsValid) (hF : J.family = I.family) (A : Mechanism J)

open Classical in
theorem pay_eq (θ : Profile B S) (u : B ⊕ S) :
    (T.lift I J hI hF A).pay θ u =
      if θ ∈ T.active then A.pay (bmMapProfile T.f T.g θ) u else 0 := rfl

open Classical in
theorem x_eq (θ : Profile B S) (e : B × S) :
    (T.lift I J hI hF A).x e θ =
      if θ ∈ T.active then A.x e (bmMapProfile T.f T.g θ) else 0 := by
  by_cases ht : θ ∈ T.active <;> simp [Mechanism.x, lift, ht]

open Classical in
theorem xB_eq (θ : Profile B S) (i : B) :
    (T.lift I J hI hF A).xB i θ =
      if θ ∈ T.active then A.xB i (bmMapProfile T.f T.g θ) else 0 := by
  by_cases ht : θ ∈ T.active <;> simp [Mechanism.xB, x_eq, ht]

open Classical in
theorem xS_eq (θ : Profile B S) (j : S) :
    (T.lift I J hI hF A).xS j θ =
      if θ ∈ T.active then A.xS j (bmMapProfile T.f T.g θ) else 0 := by
  by_cases ht : θ ∈ T.active <;> simp [Mechanism.xS, x_eq, ht]

omit [Fintype B] [Fintype S] in
theorem updateB_active {θ : Profile B S} (hθ : θ ∈ T.active) (i : B) (r : ℝ) :
    updateBuyer θ i r ∈ T.active ↔ r ∈ T.P i := by
  classical
  constructor
  · rintro ⟨h,_⟩
    simpa [updateBuyer] using h i
  · intro hr
    refine ⟨?_,hθ.2⟩
    intro k
    by_cases h : k = i
    · subst k
      simpa [updateBuyer] using hr
    · simpa [updateBuyer,Function.update_of_ne h] using hθ.1 k

omit [Fintype B] [Fintype S] in
theorem updateS_active {θ : Profile B S} (hθ : θ ∈ T.active) (j : S) (r : ℝ) :
    updateSeller θ j r ∈ T.active ↔ r ∈ T.Q j := by
  classical
  constructor
  · rintro ⟨_,h⟩
    simpa [updateSeller] using h j
  · intro hr
    refine ⟨hθ.1,?_⟩
    intro k
    by_cases h : k = j
    · subst k
      simpa [updateSeller] using hr
    · simpa [updateSeller,Function.update_of_ne h] using hθ.2 k

omit [Fintype B] [Fintype S] in
theorem map_updateB (θ : Profile B S) (i : B) (r : ℝ) :
    bmMapProfile T.f T.g (updateBuyer θ i r) =
      updateBuyer (bmMapProfile T.f T.g θ) i (T.f i r) := by
  classical
  apply Prod.ext
  · funext k
    by_cases h : k = i
    · subst k
      simp [bmMapProfile, updateBuyer]
    · simp [bmMapProfile, updateBuyer, Function.update_of_ne h]
  · rfl

omit [Fintype B] [Fintype S] in
theorem map_updateS (θ : Profile B S) (j : S) (r : ℝ) :
    bmMapProfile T.f T.g (updateSeller θ j r) =
      updateSeller (bmMapProfile T.f T.g θ) j (T.g j r) := by
  classical
  apply Prod.ext
  · rfl
  · funext k
    by_cases h : k = j
    · subst k
      simp [bmMapProfile, updateSeller]
    · simp [bmMapProfile, updateSeller, Function.update_of_ne h]

end ReportTranslation
end BilatMatch
end

section
open MeasureTheory

namespace BilatMatch
variable {B S : Type*}

theorem bm_meas_x {I : Market B S} (A : Mechanism I) (e : B × S) : Measurable (A.x e) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (A.alloc_meas e)).ennreal_toReal

theorem bm_meas_xB [Countable S] {I : Market B S} (A : Mechanism I) (i : B) : Measurable (A.xB i) :=
  Measurable.tsum (fun j => bm_meas_x A (i,j))

theorem bm_meas_xS [Countable B] {I : Market B S} (A : Mechanism I) (j : S) : Measurable (A.xS j) :=
  Measurable.tsum (fun i => bm_meas_x A (i,j))

theorem bm_meas_updateB (i : B) (r : ℝ) : Measurable (fun θ : Profile B S => updateBuyer θ i r) := by
  classical
  unfold updateBuyer
  fun_prop

theorem bm_meas_updateS (j : S) (r : ℝ) : Measurable (fun θ : Profile B S => updateSeller θ j r) := by
  classical
  unfold updateSeller
  fun_prop

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
theorem bm6_gate_ic (I : Market B S) (hI : I.IsValid) (E : B ⊕ S → Set ℝ)
    (hp : ∀ u, I.law u (E u) ≠ 0) (T : ReportTranslation B S) (hT : T.active = domainProfiles E)
    (J : Market B S) (hF : J.family = I.family) (A : Mechanism J)
    (hic : (T.lift (bm6_condMarket I E) J (bm6_cond_valid I hI E hp) hF A).IsBICOn (wholeLine B S))
    (hir : (T.lift (bm6_condMarket I E) J (bm6_cond_valid I hI E hp) hF A).IsIIROn (wholeLine B S)) :
    (T.lift I J hI hF A).IsBICOn (wholeLine B S) ∧ (T.lift I J hI hF A).IsIIROn (wholeLine B S) := by
  classical
  let M := T.lift I J hI hF A
  let K := bm6_condMarket I E
  let N := T.lift K J (bm6_cond_valid I hI E hp) hF A
  let c (u) := (bm6_activeMass I (bm6_omit E u)).toReal
  have hxb (i : B) (r : ℝ) : M.interimXB i r = c (.inl i) * N.interimXB i r := by
    apply bm6_gateB I hI E hp i r (M.xB i) (bm_meas_xB M i)
    intro θ h
    rw [show M.xB i θ = _ from T.xB_eq hI hF A θ i]
    exact if_neg (hT.symm ▸ h)
  have hpb (i : B) (r : ℝ) : M.interimPayB i r = c (.inl i) * N.interimPayB i r := by
    apply bm6_gateB I hI E hp i r (fun θ => M.pay θ (.inl i)) (M.pay_meas _)
    intro θ h
    rw [show M.pay θ (.inl i) = _ from T.pay_eq hI hF A θ (.inl i)]
    exact if_neg (hT.symm ▸ h)
  have hxs (j : S) (r : ℝ) : M.interimXS j r = c (.inr j) * N.interimXS j r := by
    apply bm6_gateS I hI E hp j r (M.xS j) (bm_meas_xS M j)
    intro θ h
    rw [show M.xS j θ = _ from T.xS_eq hI hF A θ j]
    exact if_neg (hT.symm ▸ h)
  have hps (j : S) (r : ℝ) : M.interimPayS j r = c (.inr j) * N.interimPayS j r := by
    apply bm6_gateS I hI E hp j r (fun θ => M.pay θ (.inr j)) (M.pay_meas _)
    intro θ h
    rw [show M.pay θ (.inr j) = _ from T.pay_eq hI hF A θ (.inr j)]
    exact if_neg (hT.symm ▸ h)
  have hB (i : B) (t r : ℝ) : M.utilB i t r = c (.inl i) * N.utilB i t r := by
    simp only [Mechanism.utilB,hxb,hpb]; ring
  have hS (j : S) (t r : ℝ) : M.utilS j t r = c (.inr j) * N.utilS j t r := by
    simp only [Mechanism.utilS,hxs,hps]; ring
  change M.IsBICOn _ ∧ M.IsIIROn _
  constructor
  · constructor
    · intro i t ht r hr; rw [hB,hB]; exact mul_le_mul_of_nonneg_left (hic.1 i t ht r hr) ENNReal.toReal_nonneg
    · intro j t ht r hr; rw [hS,hS]; exact mul_le_mul_of_nonneg_left (hic.2 j t ht r hr) ENNReal.toReal_nonneg
  · constructor
    · intro i t ht; rw [hB]; exact mul_nonneg ENNReal.toReal_nonneg (hir.1 i t ht)
    · intro j t ht; rw [hS]; exact mul_nonneg ENNReal.toReal_nonneg (hir.2 j t ht)
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

theorem bm6_buyer_rent_le (D : Set ℝ) (hD : D.Finite) (q u : ℝ → ℝ)
    (hu : ∀ v ∈ D, 0 ≤ u v)
    (hic : ∀ v ∈ D, ∀ w ∈ D, w ≤ v → u w + (v-w)*q w ≤ u v) (v : ℝ) (hv : v ∈ D) :
    buyerRent D q v ≤ u v := by
  classical
  let P (v : ℝ) := hD.toFinset.filter (· < v)
  have hp (v d : ℝ) : d ∈ P v ↔ d ∈ D ∧ d < v := by simp [P]
  have hrep (v : ℝ) : buyerRent D q v = ∑ r ∈ P v, (succIn D r-r)*q r := by
    unfold buyerRent
    rw [if_pos hD]
    have he : {r | r ∈ D ∧ r < v} = (P v : Set ℝ) := by ext r; exact (hp v r).symm
    rw [he, finsum_mem_eq_finite_toFinset_sum _ (P v).finite_toSet]
    rw [Finset.finite_toSet_toFinset]
  rw [hrep]
  suffices h : ∀ n v, (P v).card = n → v ∈ D → ∑ r ∈ P v, (succIn D r-r)*q r ≤ u v from
    h _ _ rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hcard hv
    by_cases hn : (P v).Nonempty
    · let d := (P v).max' hn
      have hdmem : d ∈ P v := Finset.max'_mem _ _
      have hd := (hp v d).mp hdmem
      have hle (r) (hr : r ∈ D ∧ r < v) : r ≤ d := Finset.le_max' _ _ ((hp v r).mpr hr)
      have hs : succIn D d = v := by
        unfold succIn
        apply IsLeast.csInf_eq
        refine ⟨⟨hv,hd.2⟩,?_⟩
        intro r hr
        by_contra! h
        exact (not_lt_of_ge (hle r ⟨hr.1,h⟩)) hr.2
      have hnot : d ∉ P d := by simp [hp]
      have hdecomp : P v = insert d (P d) := by
        ext r
        simp only [Finset.mem_insert,hp]
        constructor
        · intro hr
          rcases (hle r hr).lt_or_eq with h|h
          · exact .inr ⟨hr.1,h⟩
          · exact .inl h
        · rintro (rfl|hr)
          · exact hd
          · exact ⟨hr.1, hr.2.trans hd.2⟩
      have hlt : (P d).card < n := by rw [← hcard,hdecomp,Finset.card_insert_of_notMem hnot]; omega
      have hpre := ih _ hlt d rfl hd.1
      rw [hdecomp,Finset.sum_insert hnot,hs]
      linarith [hic v hv d hd.1 hd.2.le]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simpa using hu v hv

theorem bm6_seller_rent_le (D : Set ℝ) (hD : D.Finite) (q u : ℝ → ℝ)
    (hu : ∀ v ∈ D, 0 ≤ u v)
    (hic : ∀ v ∈ D, ∀ w ∈ D, v ≤ w → u w + (w-v)*q w ≤ u v) (v : ℝ) (hv : v ∈ D) :
    sellerRent D q v ≤ u v := by
  classical
  let P (v : ℝ) := hD.toFinset.filter (v < ·)
  have hp (v d : ℝ) : d ∈ P v ↔ d ∈ D ∧ v < d := by simp [P]
  have hrep (v : ℝ) : sellerRent D q v = ∑ r ∈ P v, (r-predIn D r)*q r := by
    unfold sellerRent
    rw [if_pos hD]
    have he : {r | r ∈ D ∧ v < r} = (P v : Set ℝ) := by ext r; exact (hp v r).symm
    rw [he, finsum_mem_eq_finite_toFinset_sum _ (P v).finite_toSet]
    rw [Finset.finite_toSet_toFinset]
  rw [hrep]
  suffices h : ∀ n v, (P v).card = n → v ∈ D → ∑ r ∈ P v, (r-predIn D r)*q r ≤ u v from
    h _ _ rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hcard hv
    by_cases hn : (P v).Nonempty
    · let d := (P v).min' hn
      have hdmem : d ∈ P v := Finset.min'_mem _ _
      have hd := (hp v d).mp hdmem
      have hle (r) (hr : r ∈ D ∧ v < r) : d ≤ r := Finset.min'_le _ _ ((hp v r).mpr hr)
      have hs : predIn D d = v := by
        unfold predIn
        apply IsGreatest.csSup_eq
        refine ⟨⟨hv,hd.2⟩,?_⟩
        intro r hr
        by_contra! h
        exact (not_lt_of_ge (hle r ⟨hr.1,h⟩)) hr.2
      have hnot : d ∉ P d := by simp [hp]
      have hdecomp : P v = insert d (P d) := by
        ext r
        simp only [Finset.mem_insert,hp]
        constructor
        · intro hr
          rcases (hle r hr).lt_or_eq with h|h
          · exact .inr ⟨hr.1,h⟩
          · exact .inl h.symm
        · rintro (rfl|hr)
          · exact hd
          · exact ⟨hr.1, hd.2.trans hr.2⟩
      have hlt : (P d).card < n := by rw [← hcard,hdecomp,Finset.card_insert_of_notMem hnot]; omega
      have hpre := ih _ hlt d rfl hd.1
      rw [hdecomp,Finset.sum_insert hnot,hs]
      linarith [hic v hv d hd.1 hd.2.le]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simpa using hu v hv

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
theorem bm6_dom_finite (D : B ⊕ S → Set ℝ) (hD : ∀ u, (D u).Finite) :
    (domainProfiles D).Finite := by
  have hs : ∀ u, Finite (D u) := fun u => (hD u).to_subtype
  letI (u : B ⊕ S) : Finite (D u) := hs u
  change Finite _
  apply Finite.of_injective (fun θ : domainProfiles D =>
    ((fun i : B => (⟨θ.val.1 i, θ.property.1 i⟩ : D (.inl i))),
     (fun j : S => (⟨θ.val.2 j, θ.property.2 j⟩ : D (.inr j)))))
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact congrArg (fun z => (z.1 i).val) h
  · funext j
    exact congrArg (fun z => (z.2 j).val) h

open Classical in
noncomputable def bm6_charge (D : Set ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ := if x ∈ D then p x else 0

theorem bm6_meas_charge (D : Set ℝ) (hD : D.Finite) (p : ℝ → ℝ) : Measurable (bm6_charge D p) := by
  apply measurable_of_measurable_on_compl_finite D hD
  have h : Dᶜ.domRestrict (bm6_charge D p) = fun _ => 0 := by
    funext x
    exact if_neg x.property
  rw [h]
  exact measurable_const

theorem bm6_lintegral_finite {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (hE : E.Finite) (he : ∀ᵐ x ∂μ, x ∈ E) (f : X → ENNReal) (hfin : ∀ x ∈ E, f x < ⊤) :
    (∫⁻ x, f x ∂μ) < ⊤ := by
  classical
  let c := ∑ x ∈ hE.toFinset, f x
  have hc : c < ⊤ := ENNReal.sum_lt_top.mpr fun x hx => hfin x (hE.mem_toFinset.mp hx)
  have hbound : ∀ᵐ x ∂μ, f x ≤ c := he.mono fun x hx => Finset.single_le_sum
    (fun y _ => (zero_le : 0 ≤ f y)) (hE.mem_toFinset.mpr hx)
  exact (lintegral_mono_ae hbound).trans_lt (by simpa [lintegral_const] using ENNReal.mul_lt_top hc (measure_lt_top μ Set.univ))

theorem bm6_int_finite {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (hE : E.Finite) (he : ∀ᵐ x ∂μ, x ∈ E) {f : X → ℝ} (hf : Measurable f) : Integrable f μ :=
  ⟨hf.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr
    (bm6_lintegral_finite hE he (fun x => ‖f x‖ₑ) (fun _ _ => enorm_lt_top))⟩

theorem bm6_int_any {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsFiniteMeasure μ] {E : Set X} (hE : E.Finite) (he : ∀ᵐ x ∂μ, x ∈ E)
    (f : X → ℝ) : Integrable f μ := by
  classical
  let g := E.indicator f
  have hg : Measurable g := by
    apply measurable_of_measurable_on_compl_finite E hE
    have h : Eᶜ.domRestrict g = fun _ => 0 := by
      funext x
      exact Set.indicator_of_notMem x.property _
    rw [h]
    exact measurable_const
  exact (bm6_int_finite hE he hg).congr (he.mono fun x hx => Set.indicator_of_mem hx _)

theorem bm6_admissible (J : Market B S) (hJ : J.IsValid)
    (D : B ⊕ S → Set ℝ) (hD : ∀ u, (D u).Finite) (he : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) : A.Admissible := by
  classical
  letI : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  letI : ∀ j, IsProbabilityMeasure (J.sellerLaw j) := hJ.sellerLaw_prob
  letI : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have hE := bm6_dom_finite D hD
  refine ⟨bm6_lintegral_finite hE he _ ?_, bm6_lintegral_finite hE he _ ?_, ?_, ?_⟩
  · intro θ _; rw [tsum_fintype]; exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  · intro θ _; rw [tsum_fintype]; exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  · intro i r
    apply bm6_int_finite hE he
    apply (A.pay_meas _).comp
    unfold updateBuyer
    fun_prop
  · intro j r
    apply bm6_int_finite hE he
    apply (A.pay_meas _).comp
    unfold updateSeller
    fun_prop

theorem bm6_bic_mono {J : Market B S} (A : Mechanism J) {D : B ⊕ S → Set ℝ} (hb : A.IsBICOn D) :
    (∀ i, MonotoneOn (A.interimXB i) (D (.inl i))) ∧
    (∀ j, AntitoneOn (A.interimXS j) (D (.inr j))) := by
  constructor
  · intro i x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|ht
    · rfl
    have h1 := hb.1 i x hx y hy
    have h2 := hb.1 i y hy x hx
    unfold Mechanism.utilB at h1 h2
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr h)]
  · intro j x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|ht
    · rfl
    have h1 := hb.2 j x hx y hy
    have h2 := hb.2 j y hy x hx
    unfold Mechanism.utilS at h1 h2
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr h)]

end BilatMatch
end

section
open MeasureTheory

namespace BilatMatch

private theorem bm_shuffle {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : (X × Y) × (X × Y) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) := by
  have stage₁ := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have mid := ((measurePreserving_prodAssoc μ ν ν).comp
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id ν))).comp
      (measurePreserving_prodAssoc ν μ ν).symm
  exact ((measurePreserving_prodAssoc μ μ (ν.prod ν)).symm.comp
    ((MeasurePreserving.id μ).prod mid)).comp stage₁

open Classical in
private theorem bm_select {X : Type*} [Fintype X] (μ : X → Measure ℝ)
    [∀ x, IsProbabilityMeasure (μ x)] (i : X) :
    MeasurePreserving (fun p : (X → ℝ) × (X → ℝ) => Function.update p.2 i (p.1 i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  classical
  let sel (j : X) (x : ℝ × ℝ) := if j = i then x.1 else x.2
  have each (j : X) : MeasurePreserving (sel j) ((μ j).prod (μ j)) (μ j) := by
    by_cases h : j = i
    · simpa [sel,h] using (measurePreserving_fst (μ := μ j) (ν := μ j))
    · simpa [sel,h] using (measurePreserving_snd (μ := μ j) (ν := μ j))
  have H := (measurePreserving_pi _ _ each).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ X μ μ).symm
  rw [Measure.infinitePi_eq_pi]
  convert H using 1
  funext p j
  by_cases h : j = i
  · subst j
    simp [sel]
    rfl
  · simp [sel,Function.update_of_ne h,h]
    rfl

variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm_resampleB (J : Market B S) (hJ : J.IsValid) (i : B) :
    MeasurePreserving (fun p : Profile B S × Profile B S => updateBuyer p.2 i (p.1.1 i))
      ((typeMeasure J).prod (typeMeasure J)) (typeMeasure J) := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ i, IsProbabilityMeasure (J.sellerLaw i) := hJ.sellerLaw_prob
  let μ := Measure.infinitePi J.buyerLaw
  let ν := Measure.infinitePi J.sellerLaw
  exact ((bm_select J.buyerLaw i).prod (measurePreserving_snd (μ := ν) (ν := ν))).comp (bm_shuffle μ ν)

theorem bm_resampleS (J : Market B S) (hJ : J.IsValid) (j : S) :
    MeasurePreserving (fun p : Profile B S × Profile B S => updateSeller p.2 j (p.1.2 j))
      ((typeMeasure J).prod (typeMeasure J)) (typeMeasure J) := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ i, IsProbabilityMeasure (J.sellerLaw i) := hJ.sellerLaw_prob
  let μ := Measure.infinitePi J.buyerLaw
  let ν := Measure.infinitePi J.sellerLaw
  exact ((measurePreserving_snd (μ := μ) (ν := μ)).prod (bm_select J.sellerLaw j)).comp (bm_shuffle μ ν)

theorem bm6_rev_interim (J : Market B S) (hJ : J.IsValid) (A : Mechanism J) (had : A.Admissible) :
    A.Rev = (∑ i, ∫ θ, A.interimPayB i (θ.1 i) ∂typeMeasure J) +
      (∑ j, ∫ θ, A.interimPayS j (θ.2 j) ∂typeMeasure J) := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ i, IsProbabilityMeasure (J.sellerLaw i) := hJ.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have int (u : B ⊕ S) : Integrable (fun θ => A.pay θ u) (typeMeasure J) := by
    refine ⟨(A.pay_meas u).aestronglyMeasurable, ?_⟩
    apply lt_of_le_of_lt _ had.1
    apply lintegral_mono
    intro θ
    change ‖A.pay θ u‖ₑ ≤ _
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.le_tsum (f := fun v => ENNReal.ofReal |A.pay θ v|) u
  have step {f : Profile B S × Profile B S → Profile B S}
      (hh : MeasurePreserving f ((typeMeasure J).prod (typeMeasure J)) (typeMeasure J))
      (u : B ⊕ S) :
      (∫ θ, A.pay θ u ∂typeMeasure J) = ∫ x, ∫ y, A.pay (f (x,y)) u ∂typeMeasure J ∂typeMeasure J := by
    have hi := (hh.integrable_comp (A.pay_meas u).aestronglyMeasurable).mpr (int u)
    calc
      _ = ∫ p, A.pay (f p) u ∂(typeMeasure J).prod (typeMeasure J) := by
        have hh' := integral_map (μ := (typeMeasure J).prod (typeMeasure J)) hh.measurable.aemeasurable (f := fun θ => A.pay θ u) (A.pay_meas u).aestronglyMeasurable
        rwa [hh.map_eq] at hh'
      _ = _ := integral_prod _ hi
  unfold Mechanism.Rev
  rw [show (fun θ => ∑' u : B ⊕ S, A.pay θ u) = (fun θ => ∑ u : B ⊕ S, A.pay θ u) by
    funext θ; exact tsum_fintype _]
  rw [integral_finsetSum _ fun u _ => int u,Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => step (bm_resampleB J hJ i) (.inl i)
  · exact Finset.sum_congr rfl fun j _ => step (bm_resampleS J hJ j) (.inr j)
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

noncomputable def bm6_reprice {J : Market B S} (A : Mechanism J)
    (D : B ⊕ S → Set ℝ) (hD : ∀ u, (D u).Finite) : Mechanism J :=
  { A with
    pay := fun θ u => match u with
      | .inl i => bm6_charge (D (.inl i)) (buyerEnvelopePay (D (.inl i)) (A.interimXB i)) (θ.1 i)
      | .inr j => bm6_charge (D (.inr j)) (sellerEnvelopePay (D (.inr j)) (A.interimXS j)) (θ.2 j)
    pay_meas := fun u => by
      cases u with
      | inl i => exact (bm6_meas_charge _ (hD _) _).comp ((measurable_pi_apply i).comp measurable_fst)
      | inr j => exact (bm6_meas_charge _ (hD _) _).comp ((measurable_pi_apply j).comp measurable_snd) }

theorem bm6_reprice_properties (J : Market B S) (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, (D u).Finite) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (had : A.Admissible) (hbic : A.IsBICOn (wholeLine _ _))
    (hir : A.IsIIROn (wholeLine _ _)) :
    let R := bm6_reprice A D hD
    R.Admissible ∧ (∀ i, MonotoneOn (R.interimXB i) (D (.inl i))) ∧
      (∀ j, AntitoneOn (R.interimXS j) (D (.inr j))) ∧ R.IsNormalizedEnvelope D ∧
      A.GFT = R.GFT ∧ A.Rev ≤ R.Rev := by
  classical
  let R := bm6_reprice A D hD
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (J.sellerLaw j) := hJ.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have hInt (f : Profile B S → ℝ) := bm6_int_any (bm6_dom_finite D hD) hdom f
  have hm := bm6_bic_mono A hbic
  refine ⟨bm6_admissible J hJ D hD hdom R,
    (fun i => (hm.1 i).mono (Set.subset_univ _)),
    (fun j => (hm.2 j).mono (Set.subset_univ _)), ?_,rfl,?_⟩
  · intro θ hθ
    exact ⟨fun i => if_pos (hθ.1 i),fun j => if_pos (hθ.2 j)⟩
  · rw [bm6_rev_interim J hJ A had]
    change _ ≤ ∫ θ, ∑' u : B ⊕ S, R.pay θ u ∂typeMeasure J
    simp only [tsum_fintype,Fintype.sum_sum_type]
    rw [integral_add (hInt _) (hInt _),integral_finsetSum _ (fun _ _ => hInt _),
      integral_finsetSum _ (fun _ _ => hInt _)]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro i _
      apply integral_mono_ae (hInt _) (hInt _)
      filter_upwards [hdom] with θ hθ
      have hi := bm6_buyer_rent_le (D (.inl i)) (hD _) (A.interimXB i)
        (fun t => A.utilB i t t) (fun t _ => hir.1 i t trivial)
        (fun v _ t _ _ => by
          have h := hbic.1 i v trivial t trivial
          unfold Mechanism.utilB at *
          linarith) (θ.1 i) (hθ.1 i)
      change _ ≤ bm6_charge _ _ _
      rw [bm6_charge, if_pos (hθ.1 i),buyerEnvelopePay]
      unfold Mechanism.utilB at hi
      linarith
    · apply Finset.sum_le_sum
      intro j _
      apply integral_mono_ae (hInt _) (hInt _)
      filter_upwards [hdom] with θ hθ
      have hj := bm6_seller_rent_le (D (.inr j)) (hD _) (A.interimXS j)
        (fun t => A.utilS j t t) (fun t _ => hir.2 j t trivial)
        (fun v _ t _ _ => by
          have h := hbic.2 j v trivial t trivial
          unfold Mechanism.utilS at *
          linarith) (θ.2 j) (hθ.2 j)
      change _ ≤ bm6_charge _ _ _
      rw [bm6_charge,if_pos (hθ.2 j),sellerEnvelopePay]
      unfold Mechanism.utilS at hj
      linarith
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

/-- A finite grid quantizer only uses the finite vector of threshold comparisons. -/
theorem bm_meas_floor (G : Finset ℝ) : Measurable (floorTo (G : Set ℝ)) := by
  classical
  let output (p : G → Prop) := sSup {x : ℝ | ∃ g : G, x = g.val ∧ p g}
  have hm : Measurable (fun t : ℝ => fun g : G => g.val ≤ t) :=
    measurable_pi_lambda _ fun _ => measurableSet_setOfPred.mp measurableSet_Ici
  have hf : Measurable output := measurable_of_countable _
  convert hf.comp hm using 1
  funext t
  change sSup {x : ℝ | x ∈ G ∧ x ≤ t} = sSup {x : ℝ | ∃ g : G, x = g.val ∧ g.val ≤ t}
  congr 1
  ext t'
  constructor
  · rintro ⟨hG,ht⟩
    exact ⟨⟨t',hG⟩,rfl,ht⟩
  · rintro ⟨g,rfl,hg⟩
    exact ⟨g.property,hg⟩

theorem bm_meas_ceil (G : Finset ℝ) : Measurable (ceilTo (G : Set ℝ)) := by
  classical
  let output (p : G → Prop) := sInf {x : ℝ | ∃ g : G, x = g.val ∧ p g}
  have hm : Measurable (fun t : ℝ => fun g : G => t ≤ g.val) :=
    measurable_pi_lambda _ fun _ => measurableSet_setOfPred.mp measurableSet_Iic
  have hf : Measurable output := measurable_of_countable _
  convert hf.comp hm using 1
  funext t
  change sInf {x : ℝ | x ∈ G ∧ t ≤ x} = sInf {x : ℝ | ∃ g : G, x = g.val ∧ t ≤ g.val}
  congr 1
  ext t'
  constructor
  · rintro ⟨hG,ht⟩
    exact ⟨⟨t',hG⟩,rfl,ht⟩
  · rintro ⟨g,rfl,hg⟩
    exact ⟨g.property,hg⟩

theorem bm_floor_le (G : Finset ℝ) (t : ℝ) (h : ∃ g ∈ G, g ≤ t) : floorTo (G : Set ℝ) t ≤ t :=
  csSup_le (by simpa only [Set.nonempty_def, Set.mem_ofPred_eq, Finset.mem_coe] using h)
    (fun _ hx => hx.2)

theorem bm_floor_grid (G : Finset ℝ) (t : ℝ) (h : ∃ g ∈ G, g ≤ t) :
    floorTo (G : Set ℝ) t ∈ G := by
  classical
  let T := G.filter (· ≤ t)
  have ht : T.Nonempty := by simpa [T, Finset.Nonempty, and_assoc] using h
  have hmax := Finset.max'_mem T ht
  have hEq : floorTo (G : Set ℝ) t = T.max' ht := by
    refine IsGreatest.csSup_eq ?_
    · exact ⟨Finset.mem_filter.mp hmax, fun x hx => Finset.le_max' T x (Finset.mem_filter.mpr hx)⟩
  rw [hEq]
  exact (Finset.mem_filter.mp hmax).1

end BilatMatch
end

section
open MeasureTheory Filter
namespace BilatMatch

def bmLevel (n : ℕ) : ℝ := (n : ℝ) + 1
private def bmLevelZ (n : ℕ) : ℤ := (n : ℤ) + 1
private theorem bm_castLevel (n : ℕ) : (bmLevelZ n : ℝ) = bmLevel n := by
  simp [bmLevelZ, bmLevel]

noncomputable def bmUniformGrid (n : ℕ) : Finset ℝ :=
  (Finset.Icc (-(bmLevelZ n)^2) ((bmLevelZ n)^2)).image (fun k : ℤ => (k : ℝ) / bmLevel n)

private theorem bmLevel_pos (n : ℕ) : 0 < bmLevel n := by unfold bmLevel; positivity

private theorem bm_mem_uniform {n : ℕ} {k : ℤ} (hlo : -((bmLevelZ n)^2) ≤ k)
    (hhi : k ≤ (bmLevelZ n)^2) : (k : ℝ) / bmLevel n ∈ bmUniformGrid n :=
  Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hlo,hhi⟩)

theorem bm_grid_endpoints (n : ℕ) :
    -bmLevel n ∈ bmUniformGrid n ∧ bmLevel n ∈ bmUniformGrid n ∧
      (↑(bmUniformGrid n) : Set ℝ) ⊆ Set.Icc (-bmLevel n) (bmLevel n) := by
  have ha := bmLevel_pos n
  have hsq : -(bmLevelZ n)^2 ≤ (bmLevelZ n)^2 := by nlinarith [sq_nonneg (bmLevelZ n)]
  have hmin := bm_mem_uniform (n:=n) le_rfl hsq
  have hmax := bm_mem_uniform (n:=n) hsq le_rfl
  push_cast at hmin hmax
  rw [bm_castLevel] at hmin hmax
  constructor
  · convert hmin using 1
    field_simp
  constructor
  · convert hmax using 1
    field_simp
  · intro t ht
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
    have hlo' : -(bmLevel n)^2 ≤ (k:ℝ) := by rw [← bm_castLevel]; exact_mod_cast hlo
    have hhi' : (k:ℝ) ≤ (bmLevel n)^2 := by rw [← bm_castLevel]; exact_mod_cast hhi
    exact ⟨(le_div_iff₀ ha).mpr (by nlinarith), (div_le_iff₀ ha).mpr (by nlinarith)⟩

theorem bm_grid_rounding (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (-bmLevel n) (bmLevel n)) :
    let G := (bmUniformGrid n : Set ℝ)
    (floorTo G t ∈ G ∧ floorTo G t ≤ t ∧ t - floorTo G t ≤ 1 / bmLevel n) ∧
    (ceilTo G t ∈ G ∧ t ≤ ceilTo G t ∧ ceilTo G t - t ≤ 1 / bmLevel n) := by
  classical
  let a := bmLevel n
  have ha : 0 < a := bmLevel_pos n
  have hlo : -(a^2) ≤ t*a := by nlinarith [mul_le_mul_of_nonneg_right ht.1 ha.le]
  have hhi : t*a ≤ a^2 := by nlinarith [mul_le_mul_of_nonneg_right ht.2 ha.le]
  have hlo' : (↑(-(bmLevelZ n)^2) : ℝ) ≤ t*a := by push_cast; rwa [bm_castLevel]
  have hhi' : t*a ≤ (↑((bmLevelZ n)^2) : ℝ) := by push_cast; rwa [bm_castLevel]
  let lo := ⌊t*a⌋
  let hi := ⌈t*a⌉
  have hl0 := Int.floor_le (t*a)
  have hl1 := Int.lt_floor_add_one (t*a)
  have hu0 := Int.le_ceil (t*a)
  have hu1 := Int.ceil_lt_add_one (t*a)
  have hlG : (lo : ℝ) / a ∈ bmUniformGrid n :=
    bm_mem_uniform (Int.le_floor.mpr hlo') (Int.cast_le.mp (hl0.trans hhi'))
  have huG : (hi : ℝ) / a ∈ bmUniformGrid n :=
    bm_mem_uniform (Int.cast_le.mp (hlo'.trans hu0)) (Int.ceil_le.mpr hhi')
  have hlt : (lo:ℝ)/a ≤ t := (div_le_iff₀ ha).mpr hl0
  have hut : t ≤ (hi:ℝ)/a := (le_div_iff₀ ha).mpr hu0
  have hfl := bm_floor_le (bmUniformGrid n) t ⟨_,hlG,hlt⟩
  have hlf : (lo:ℝ)/a ≤ floorTo (bmUniformGrid n : Set ℝ) t :=
    le_csSup ⟨t,fun _ hx => hx.2⟩ ⟨hlG,hlt⟩
  let T := (bmUniformGrid n).filter (t ≤ ·)
  have htT : T.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨huG,hut⟩⟩
  have hmin := Finset.mem_filter.mp (Finset.min'_mem T htT)
  have hy : ceilTo (bmUniformGrid n : Set ℝ) t = T.min' htT :=
    IsLeast.csInf_eq ⟨hmin,fun x hx => Finset.min'_le T x (Finset.mem_filter.mpr hx)⟩
  have huf : ceilTo (bmUniformGrid n : Set ℝ) t ≤ (hi:ℝ)/a :=
    csInf_le ⟨t,fun _ hx => hx.2⟩ ⟨huG,hut⟩
  refine ⟨⟨bm_floor_grid (bmUniformGrid n) t ⟨_,hlG,hlt⟩,hfl,?_⟩,
    ⟨hy ▸ hmin.1,hy ▸ hmin.2,?_⟩⟩
  · change t - _ ≤ 1/a
    apply (sub_le_sub_left hlf t).trans
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ ha]
    linarith
  · change _ - t ≤ 1/a
    apply (sub_le_sub_right huf t).trans
    rw [sub_le_iff_le_add, div_le_iff₀ ha]
    rw [add_mul, div_mul_cancel₀ _ ha.ne']
    linarith

end BilatMatch
end

section
open MeasureTheory Filter
namespace BilatMatch
variable {B S : Type*}

private def bmP (n : ℕ) := proj (-bmLevel n) (bmLevel n)
private theorem bmPm (n : ℕ) : Measurable (bmP n) := by unfold bmP proj; fun_prop
private theorem bmPmem (n : ℕ) (t : ℝ) : bmP n t ∈ Set.Icc (-bmLevel n) (bmLevel n) := by
  have h : 0 ≤ bmLevel n := by unfold bmLevel; positivity
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

noncomputable def bmGridLaw (I : Market B S) (n : ℕ) (u : B ⊕ S) : Measure ℝ :=
  (I.law u).map (roundMap (-bmLevel n) (bmLevel n) (fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)) u)

private theorem bmGridMapB (n : ℕ) (i : B) :
    roundMap (-bmLevel n) (bmLevel n) (fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)) (.inl i) =
      floorTo (bmUniformGrid n : Set ℝ) ∘ bmP n := by
  funext x
  simp [roundMap, (bmUniformGrid n).finite_toSet, bmP]

private theorem bmGridMapS (n : ℕ) (j : S) :
    roundMap (-bmLevel n) (bmLevel n) (fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)) (.inr j) =
      ceilTo (bmUniformGrid n : Set ℝ) ∘ bmP n := by
  funext x
  simp [roundMap, (bmUniformGrid n).finite_toSet, bmP]

theorem bmGridLaw_finite (I : Market B S) (hI : I.IsValid) (n : ℕ) :
    ∀ u, IsProbabilityMeasure (bmGridLaw I n u) ∧
      bmGridLaw I n u (↑(bmUniformGrid n) : Set ℝ)ᶜ = 0 := by
  classical
  let G := (bmUniformGrid n : Set ℝ)
  let r := roundMap (-bmLevel n) (bmLevel n) (fun _ : B ⊕ S => G)
  have m (u : B ⊕ S) : Measurable (r u) := by
    cases u with
    | inl i => simpa only [r,G,bmGridMapB] using (bm_meas_floor (bmUniformGrid n)).comp (bmPm n)
    | inr j => simpa only [r,G,bmGridMapS] using (bm_meas_ceil (bmUniformGrid n)).comp (bmPm n)
  have mr (u : B ⊕ S) (t : ℝ) : r u t ∈ G := by
    have hk := bm_grid_rounding n (bmP n t) (bmPmem n t)
    cases u with
    | inl i => simpa only [r,G,bmGridMapB,Function.comp_apply] using hk.1.1
    | inr j => simpa only [r,G,bmGridMapS,Function.comp_apply] using hk.2.1
  intro u
  let : IsProbabilityMeasure (I.law u) := by cases u with
    | inl i => exact hI.buyerLaw_prob i
    | inr j => exact hI.sellerLaw_prob j
  refine ⟨Measure.isProbabilityMeasure_map (m u).aemeasurable, ?_⟩
  change (I.law u).map (r u) Gᶜ = 0
  rw [Measure.map_apply (m u) (bmUniformGrid n).finite_toSet.measurableSet.compl]
  exact mem_ae_iff.mp (Filter.Eventually.of_forall (mr u))

end BilatMatch
end

section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

def bmGate (B S : Type*) (n : ℕ) : B ⊕ S → Set ℝ :=
  Sum.elim (fun _ => Ici (-bmLevel n)) (fun _ => Iic (bmLevel n))

private theorem gateMem (x : ℝ) : ∀ᶠ n in atTop, x ∈ Icc (-bmLevel n) (bmLevel n) := by
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (|x| : ℝ)
  filter_upwards [hev] with n hn
  unfold bmLevel
  exact ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩

private theorem atGate (θ : Profile B S) : ∀ᶠ n in atTop, θ ∈ domainProfiles (bmGate B S n) := by
  have hb : ∀ᶠ n in atTop, ∀ i, θ.1 i ∈ Icc (-bmLevel n) (bmLevel n) :=
    eventually_all.mpr fun i => gateMem _
  have hs : ∀ᶠ n in atTop, ∀ j, θ.2 j ∈ Icc (-bmLevel n) (bmLevel n) :=
    eventually_all.mpr fun j => gateMem _
  filter_upwards [hb,hs] with n h h'
  exact ⟨fun i => (h i).1,fun j => (h' j).2⟩

theorem bmGate_meas (n : ℕ) (z : B ⊕ S) : MeasurableSet (bmGate B S n z) := by
  cases z <;> first | exact measurableSet_Ici | exact measurableSet_Iic

private theorem gateMeas (n : ℕ) : MeasurableSet (domainProfiles (bmGate B S n)) := by
  change MeasurableSet ({θ : Profile B S | ∀ i, θ.1 i ∈ bmGate B S n (.inl i)} ∩
    {θ | ∀ j, θ.2 j ∈ bmGate B S n (.inr j)})
  apply MeasurableSet.inter <;> simp only [Set.ofPred_forall] <;> apply MeasurableSet.iInter
  · intro i; exact (bmGate_meas n (.inl i)).preimage ((measurable_pi_apply i).comp measurable_fst)
  · intro j; exact (bmGate_meas n (.inr j)).preimage ((measurable_pi_apply j).comp measurable_snd)

theorem bmGate_eventually_positive (I : Market B S) (hI : I.IsValid) :
    ∀ᶠ n in atTop, ∀ z, I.law z (bmGate B S n z) ≠ 0 := by
  apply eventually_all.mpr
  intro z
  have hmono : Monotone (fun n => bmGate B S n z) := by
    intro a b hab
    cases z with
    | inl i => apply Ici_subset_Ici.mpr; exact neg_le_neg (by unfold bmLevel; exact_mod_cast Nat.succ_le_succ hab)
    | inr j => apply Iic_subset_Iic.mpr; unfold bmLevel; exact_mod_cast Nat.succ_le_succ hab
  have he : (⋃ n, bmGate B S n z) = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨n,hn⟩ := (gateMem t).exists
    exact mem_iUnion.mpr ⟨n,by cases z with | inl _ => exact hn.1 | inr _ => exact hn.2⟩
  let : IsProbabilityMeasure (I.law z) := by cases z with
    | inl i => exact hI.buyerLaw_prob i
    | inr j => exact hI.sellerLaw_prob j
  have hp : ∃ n, I.law z (bmGate B S n z) ≠ 0 := by
    by_contra! h
    have hU := measure_iUnion_null h
    rw [he,measure_univ] at hU
    exact one_ne_zero hU
  obtain ⟨N,hN⟩ := hp
  exact (eventually_ge_atTop N).mono fun n hn => (lt_of_lt_of_le (zero_lt_iff.mpr hN) (measure_mono (hmono hn))).ne'

private noncomputable def g b s (n : ℕ) := @roundMap b s (-bmLevel n) (bmLevel n) (fun _ => (bmUniformGrid n : Set ℝ))
private noncomputable def φ (n : ℕ) := @bmMapProfile B S (fun i => g B S n (.inl i)) (fun j => g B S n (.inr j))

private theorem gBuyer (n : ℕ) (i : B) (t : ℝ) : g B S n (.inl i) t =
    floorTo (bmUniformGrid n : Set ℝ) (proj (-bmLevel n) (bmLevel n) t) := by
  simp [g,roundMap,(bmUniformGrid n).finite_toSet]
private theorem gSeller (n : ℕ) (j : S) (t : ℝ) : g B S n (.inr j) t =
    ceilTo (bmUniformGrid n : Set ℝ) (proj (-bmLevel n) (bmLevel n) t) := by
  simp [g,roundMap,(bmUniformGrid n).finite_toSet]

private theorem gm (n : ℕ) (z : B ⊕ S) : Measurable (g B S n z) := by
  have mp : Measurable (proj (-bmLevel n) (bmLevel n)) := by unfold proj; fun_prop
  cases z with
  | inl i => simpa only [show g B S n (.inl i) = _ from funext (gBuyer n i), ← Function.comp_def] using (bm_meas_floor (bmUniformGrid n)).comp mp
  | inr j => simpa only [show g B S n (.inr j) = _ from funext (gSeller n j), ← Function.comp_def] using (bm_meas_ceil (bmUniformGrid n)).comp mp

private theorem gPres (I : Market B S) (hI : I.IsValid) (n : ℕ) :
    MeasurePreserving (φ (B:=B) (S:=S) n) (typeMeasure I) (typeMeasure (I.withLaws (bmGridLaw I n))) :=
  bm_map_preserving I hI (fun i => g B S n (.inl i)) (fun j => g B S n (.inr j))
    (fun i => gm n (.inl i)) (fun j => gm n (.inr j))

private theorem gLim (z : B ⊕ S) (t : ℝ) : Tendsto (fun n => g B S n z t) atTop (𝓝 t) := by
  have hδ : Tendsto (fun n => (1 / bmLevel n : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlimL : Tendsto (fun n => t-1/bmLevel n) atTop (𝓝 t) := by simpa using (tendsto_const_nhds (x:=t)).sub hδ
  have hlimU : Tendsto (fun n => t+1/bmLevel n) atTop (𝓝 t) := by simpa using (tendsto_const_nhds (x:=t)).add hδ
  cases z with
  | inl i =>
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlimL tendsto_const_nhds
    · filter_upwards [gateMem t] with n hn
      rw [gBuyer,show proj (-bmLevel n) (bmLevel n) t = t by simp [proj,min_eq_right hn.2,max_eq_right hn.1]]
      linarith [(bm_grid_rounding n t hn).1.2.2]
    · filter_upwards [gateMem t] with n hn
      rw [gBuyer,show proj (-bmLevel n) (bmLevel n) t = t by simp [proj,min_eq_right hn.2,max_eq_right hn.1]]
      exact (bm_grid_rounding n t hn).1.2.1
  | inr j =>
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimU
    · filter_upwards [gateMem t] with n hn
      rw [gSeller,show proj (-bmLevel n) (bmLevel n) t = t by simp [proj,min_eq_right hn.2,max_eq_right hn.1]]
      exact (bm_grid_rounding n t hn).2.2.1
    · filter_upwards [gateMem t] with n hn
      rw [gSeller,show proj (-bmLevel n) (bmLevel n) t = t by simp [proj,min_eq_right hn.2,max_eq_right hn.1]]
      linarith [(bm_grid_rounding n t hn).2.2.2]

private noncomputable def gateScore (I : Market B S) (θ : Profile B S) : ENNReal :=
  ⨆ M ∈ I.family, ∑' e : M, ENNReal.ofReal (θ.1 e.val.1 - θ.2 e.val.2)

private theorem scoreMeas (I : Market B S) : Measurable (gateScore I) := by
  classical
  refine Measurable.iSup fun M => Measurable.iSup fun _ => Measurable.tsum fun e : M => ?_
  exact (((measurable_pi_apply e.val.1).comp measurable_fst).sub
    ((measurable_pi_apply e.val.2).comp measurable_snd)).ennreal_ofReal

private theorem gClip (n : ℕ) (x : ℝ) : proj (-bmLevel n) (bmLevel n) x ∈ Icc (-bmLevel n) (bmLevel n) := by
  have h0 : 0 ≤ bmLevel n := by unfold bmLevel; positivity
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

private theorem clipped_le_pos (l u v c : ℝ) (hl : l ≤ u) :
    ENNReal.ofReal (proj l u v - proj l u c) ≤ ENNReal.ofReal (v-c) := by
  by_cases hv : v ≤ l
  · have he : proj l u v = l := max_eq_left ((min_le_right _ _).trans hv)
    rw [he,proj,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_max_left _ _))]; exact zero_le
  by_cases hc : u ≤ c
  · have he : proj l u c = u := by simp [proj,min_eq_left hc,max_eq_right hl]
    rw [he,proj,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (max_le hl (min_le_left _ _)))]; exact zero_le
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_sub (max_le (le_of_not_ge hv) (min_le_right _ _))
    (by unfold proj; rw [min_eq_right (le_of_not_ge hc)]; exact le_max_right _ _)

private theorem gateScore_le (I : Market B S) (n : ℕ) (θ : Profile B S) : gateScore I (φ n θ) ≤ gateScore I θ := by
  refine iSup_mono fun M => iSup_mono fun _ => ENNReal.tsum_le_tsum fun e : M => ?_
  change ENNReal.ofReal (g B S n (.inl e.val.1) (θ.1 _) - g B S n (.inr e.val.2) (θ.2 _)) ≤ _
  rw [gBuyer, gSeller]
  apply le_trans _ (clipped_le_pos (-bmLevel n) (bmLevel n) _ _ (by unfold bmLevel; linarith [Nat.cast_nonneg (α:=ℝ) n]))
  exact ENNReal.ofReal_le_ofReal (sub_le_sub
    (bm_grid_rounding n _ (gClip n (θ.1 e.val.1))).1.2.1 (bm_grid_rounding n _ (gClip n (θ.2 e.val.2))).2.2.1)

private theorem scoreLimit (I : Market B S) (θ : Profile B S) :
    Tendsto (fun n => gateScore I (φ n θ)) atTop (𝓝 (gateScore I θ)) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨M,hm⟩ := lt_iSup_iff.mp ha
    obtain ⟨hM,hv⟩ := lt_iSup_iff.mp hm
    have hc : Tendsto (fun n => ∑' e : M, ENNReal.ofReal ((φ n θ).1 e.val.1 - (φ n θ).2 e.val.2)) atTop
        (𝓝 (∑' e : M, ENNReal.ofReal (θ.1 e.val.1 - θ.2 e.val.2))) := by
      simp only [tsum_fintype]
      exact tendsto_finsetSum _ (fun e _ => ENNReal.tendsto_ofReal
          ((gLim (Sum.inl e.val.1 : B ⊕ S) _).sub (gLim (Sum.inr e.val.2 : B ⊕ S) _)))
    exact (hc.eventually (Ioi_mem_nhds hv)).mono fun n h =>
      h.trans_le (le_iSup₂_of_le M hM le_rfl)
  · intro b hb; exact Eventually.of_forall fun n => (gateScore_le I n θ).trans_lt hb


/-- Gating plus common projection and mesh refinement recovers the unrestricted first best.
The conditional markets and their rounded versions have finite benchmarks whenever the
conditioning event has positive chance. -/
theorem bmGate_grid_converges (I : Market B S) (hI : I.IsValid) (hfin : FB I < ⊤) :
    let E := bmGate B S
    let K := fun n => bm6_condMarket I (E n)
    let J := fun n => (K n).withLaws (bmGridLaw (K n) n)
    (∀ᶠ n in atTop, (∀ z, I.law z (E n z) ≠ 0) ∧ FB (J n) < ⊤) ∧
    Tendsto (fun n => (bm6_activeMass I (E n)).toReal * (FB (J n)).toReal) atTop (𝓝 (FB I).toReal) := by
  classical
  let E := bmGate B S
  let K := fun n => bm6_condMarket I (E n)
  let J := fun n => (K n).withLaws (bmGridLaw (K n) n)
  let W := fun n => (domainProfiles (E n)).indicator (fun θ => gateScore I (φ n θ))
  have hm (n : ℕ) : Measurable (W n) :=
    ((scoreMeas I).comp (gPres I hI n).measurable).indicator (gateMeas n)
  have hle (n : ℕ) (θ : Profile B S) : W n θ ≤ gateScore I θ := by
    by_cases h : θ ∈ domainProfiles (E n)
    · simpa [W,h] using gateScore_le I n θ
    · simp [W,h]
  have hlim (θ : Profile B S) : Tendsto (fun n => W n θ) atTop (𝓝 (gateScore I θ)) :=
    (scoreLimit I θ).congr' ((atGate θ).mono fun n hn =>
      (indicator_of_mem (show θ ∈ domainProfiles (E n) from hn) _).symm)
  have hpi := tendsto_lintegral_of_dominated_convergence (μ:=typeMeasure I) (gateScore I) hm
    (fun n => Eventually.of_forall (hle n)) hfin.ne (Eventually.of_forall hlim)
  have heq (n : ℕ) (hn : ∀ z, I.law z (E n z) ≠ 0) :
      (∫⁻ θ, W n θ ∂typeMeasure I) = bm6_activeMass I (E n) * FB (J n) := by
    rw [show (∫⁻ θ, W n θ ∂typeMeasure I) = ∫⁻ θ in domainProfiles (E n), gateScore I (φ n θ) ∂typeMeasure I from
      lintegral_indicator (gateMeas n) _]
    rw [bm6_cond_profile I hI (E n) hn,lintegral_smul_measure,smul_eq_mul]
    congr 1
    exact (gPres (K n) (bm6_cond_valid I hI (E n) hn) n).lintegral_comp (scoreMeas I)
  have hlim' : Tendsto (fun n => bm6_activeMass I (E n) * FB (J n)) atTop (𝓝 (FB I)) :=
    hpi.congr' ((bmGate_eventually_positive I hI).mono (fun n h => heq n h))
  refine ⟨?_,?_⟩
  · filter_upwards [bmGate_eventually_positive I hI] with n hn
    refine ⟨hn,?_⟩
    have hprod : bm6_activeMass I (E n) ≠ 0 := by
      unfold bm6_activeMass
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hn (.inl i)))
        (Finset.prod_ne_zero_iff.mpr (fun j _ => hn (.inr j)))
    have hfin' : bm6_activeMass I (E n) * FB (J n) < ⊤ := (heq n hn) ▸ ((lintegral_mono (hle n)).trans_lt hfin)
    by_contra! hj
    rw [top_le_iff.mp hj,ENNReal.mul_top hprod] at hfin'
    exact hfin'.false
  · simpa only [Function.comp_def,ENNReal.toReal_mul] using (ENNReal.tendsto_toReal hfin.ne).comp hlim'

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Countable B] [Countable S] {I J : Market B S}

/-- Countable intersections of coordinatewise almost-sure facts hold for a random profile. -/
theorem bm_joint_ae (I : Market B S) (hI : I.IsValid) (P : B → ℝ → Prop) (Q : S → ℝ → Prop)
    (hp : ∀ i, ∀ᵐ t ∂I.buyerLaw i, P i t) (hq : ∀ j, ∀ᵐ t ∂I.sellerLaw j, Q j t) :
    ∀ᵐ θ ∂typeMeasure I, (∀ i, P i (θ.1 i)) ∧ ∀ j, Q j (θ.2 j) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  apply Filter.Eventually.and <;> rw [ae_all_iff]
  · intro i
    have h : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    exact h.quasiMeasurePreserving.tendsto_ae (hp i)
  · intro j
    have h : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    exact h.quasiMeasurePreserving.tendsto_ae (hq j)

theorem bmDomain_ae (J : Market B S) (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, ∀ᵐ t ∂J.law u, t ∈ D u) : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D :=
  bm_joint_ae J hJ (fun i t => t ∈ D (.inl i)) (fun j t => t ∈ D (.inr j))
    (fun i => hD (.inl i)) (fun j => hD (.inr j))

namespace ReportTranslation
variable (T : ReportTranslation B S)

end ReportTranslation
end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

noncomputable def bmBuyUtil (D : Finset ℝ) (q : ℝ → ℝ) (t r : ℝ) : ℝ :=
  t * q r - buyerEnvelopePay (D : Set ℝ) q r

/-- On adjacent grid points, the envelope makes the buyer indifferent at the upper endpoint. -/
theorem bm_buyer_adjacent (D : Finset ℝ) (q : ℝ → ℝ) {d s : ℝ}
    (hd : d ∈ D) (hs : s ∈ D) (hds : d < s) (hnext : ∀ z ∈ D, d < z → s ≤ z) :
    bmBuyUtil D q s d = bmBuyUtil D q s s := by
  classical
  have hsuc : succIn (D : Set ℝ) d = s :=
    (show IsLeast {z : ℝ | z ∈ D ∧ d < z} s from ⟨⟨hs,hds⟩,fun z hz => hnext z hz.1 hz.2⟩).csInf_eq
  let small : Set ℝ := {z | z ∈ D ∧ z < d}
  have hsets : {z : ℝ | z ∈ D ∧ z < s} = insert d small := by
    ext z
    change (z ∈ D ∧ z < s) ↔ z = d ∨ (z ∈ D ∧ z < d)
    constructor
    · rintro ⟨hz,hzs⟩
      by_cases h : z = d
      · exact Or.inl h
      · exact Or.inr ⟨hz, lt_of_not_ge fun hdz => (not_le_of_gt hzs) (hnext z hz (lt_of_le_of_ne hdz (Ne.symm h)))⟩
    · rintro (rfl|⟨hz,hzd⟩)
      · exact ⟨hd,hds⟩
      · exact ⟨hz,hzd.trans hds⟩
  have hnot : d ∉ small := fun h => lt_irrefl d h.2
  have hfin : small.Finite := D.finite_toSet.subset fun _ hz => hz.1
  have hr : buyerRent (D : Set ℝ) q s = (s-d)*q d + buyerRent (D : Set ℝ) q d := by
    simp only [buyerRent, if_pos D.finite_toSet]
    change (∑ᶠ z ∈ {z : ℝ | z ∈ D ∧ z < s}, (succIn (D : Set ℝ) z - z)*q z) = _
    rw [hsets, finsum_mem_insert _ hnot hfin, hsuc]
    rfl
  unfold bmBuyUtil buyerEnvelopePay
  linarith only [hr]

theorem bm_floor_menu (D : Finset ℝ) (q : ℝ → ℝ) (hn : ∀ d ∈ D, 0 ≤ q d)
    (hm : MonotoneOn q (D : Set ℝ))
    (hic : ∀ d ∈ D, ∀ r ∈ D, bmBuyUtil D q d r ≤ bmBuyUtil D q d d)
    (hir : ∀ d ∈ D, 0 ≤ bmBuyUtil D q d d) (t : ℝ) :
    ((∃ d ∈ D, d ≤ t) → 0 ≤ bmBuyUtil D q t (floorTo (D : Set ℝ) t) ∧
      ∀ r ∈ D, bmBuyUtil D q t r ≤ bmBuyUtil D q t (floorTo (D : Set ℝ) t)) ∧
    ((¬ ∃ d ∈ D, d ≤ t) → ∀ r ∈ D, bmBuyUtil D q t r ≤ 0) := by
  classical
  constructor
  · rintro ⟨a,ha,hat⟩
    let lower := D.filter (· ≤ t)
    have hne : lower.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hat⟩⟩
    let d := lower.max' hne
    have hd := Finset.mem_filter.mp (lower.max'_mem hne)
    have hmax : ∀ r ∈ D, r ≤ t → r ≤ d := fun r hr hrt => lower.le_max' r (Finset.mem_filter.mpr ⟨hr,hrt⟩)
    have hfloor : floorTo (D : Set ℝ) t = d :=
      (show IsGreatest {z : ℝ | z ∈ D ∧ z ≤ t} d from ⟨hd, fun z hz => hmax z hz.1 hz.2⟩).csSup_eq
    rw [hfloor]
    constructor
    · have h1 := hir d hd.1
      have h2 := mul_nonneg (sub_nonneg.mpr hd.2) (hn d hd.1)
      unfold bmBuyUtil at *
      nlinarith only [h1,h2]
    · intro r hr
      by_cases hrd : r ≤ d
      · have h1 := hic d hd.1 r hr
        have h2 := mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr (hm hr hd.1 hrd))
        unfold bmBuyUtil at *
        nlinarith only [h1,h2]
      · let upper := D.filter (d < ·)
        have hu : upper.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,lt_of_not_ge hrd⟩⟩
        let s := upper.min' hu
        have hs := Finset.mem_filter.mp (upper.min'_mem hu)
        have hnext : ∀ z ∈ D, d < z → s ≤ z := fun z hz hdz => upper.min'_le z (Finset.mem_filter.mpr ⟨hz,hdz⟩)
        have hts : t ≤ s := le_of_not_ge fun hst => (not_le_of_gt hs.2) (hmax s hs.1 hst)
        have h1 := hic s hs.1 r hr
        rw [← bm_buyer_adjacent D q hd.1 hs.1 hs.2 hnext] at h1
        have h2 := mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr (hm hd.1 hr (le_of_not_ge hrd)))
        unfold bmBuyUtil at *
        nlinarith only [h1,h2]
  · intro h r hr
    let m := D.min' ⟨r,hr⟩
    have hmin : m ∈ D := D.min'_mem _
    have htm : t ≤ m := le_of_not_ge fun hmt => h ⟨m,hmin,hmt⟩
    have hempty : {z : ℝ | z ∈ D ∧ z < m} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => (not_le_of_gt hz.2) (D.min'_le _ hz.1)
    have hz : bmBuyUtil D q m m = 0 := by
      simp [bmBuyUtil,buyerEnvelopePay,buyerRent,D.finite_toSet,hempty]
    have h1 := hic m hmin r hr
    rw [hz] at h1
    have h2 := mul_nonneg (sub_nonneg.mpr htm) (hn r hr)
    unfold bmBuyUtil at *
    nlinarith only [h1,h2]

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

noncomputable def bmSellUtil (D : Finset ℝ) (q : ℝ → ℝ) (t r : ℝ) : ℝ :=
  -(t * q r) - sellerEnvelopePay (D : Set ℝ) q r

/-- For adjacent costs, reporting the upper endpoint or the lower gives the same utility at the lower endpoint. -/
theorem bm_seller_adjacent (D : Finset ℝ) (q : ℝ → ℝ) {d s : ℝ}
    (hd : d ∈ D) (hs : s ∈ D) (hds : d < s) (hprev : ∀ z ∈ D, z < s → z ≤ d) :
    bmSellUtil D q d s = bmSellUtil D q d d := by
  classical
  have hpred : predIn (D : Set ℝ) s = d :=
    (show IsGreatest {z : ℝ | z ∈ D ∧ z < s} d from ⟨⟨hd,hds⟩,fun z hz => hprev z hz.1 hz.2⟩).csSup_eq
  let upper : Set ℝ := {z | z ∈ D ∧ s < z}
  have hsets : {z : ℝ | z ∈ D ∧ d < z} = insert s upper := by
    ext z
    change (z ∈ D ∧ d < z) ↔ z = s ∨ (z ∈ D ∧ s < z)
    constructor
    · rintro ⟨hz,hdz⟩
      by_cases h : z = s
      · exact Or.inl h
      · exact Or.inr ⟨hz, lt_of_not_ge fun hzs => (not_le_of_gt hdz) (hprev z hz (lt_of_le_of_ne hzs h))⟩
    · rintro (rfl|⟨hz,hsz⟩)
      · exact ⟨hs,hds⟩
      · exact ⟨hz,hds.trans hsz⟩
  have hnot : s ∉ upper := fun h => lt_irrefl s h.2
  have hfin : upper.Finite := D.finite_toSet.subset fun _ hz => hz.1
  have hr : sellerRent (D : Set ℝ) q d = (s-d)*q s + sellerRent (D : Set ℝ) q s := by
    simp only [sellerRent, if_pos D.finite_toSet]
    change (∑ᶠ z ∈ {z : ℝ | z ∈ D ∧ d < z}, (z - predIn (D : Set ℝ) z)*q z) = _
    rw [hsets, finsum_mem_insert _ hnot hfin, hpred]
    rfl
  unfold bmSellUtil sellerEnvelopePay
  linarith only [hr]

theorem bm_ceil_menu (D : Finset ℝ) (q : ℝ → ℝ) (hn : ∀ d ∈ D, 0 ≤ q d)
    (hm : AntitoneOn q (D : Set ℝ))
    (hic : ∀ d ∈ D, ∀ r ∈ D, bmSellUtil D q d r ≤ bmSellUtil D q d d)
    (hir : ∀ d ∈ D, 0 ≤ bmSellUtil D q d d) (t : ℝ) :
    ((∃ d ∈ D, t ≤ d) → 0 ≤ bmSellUtil D q t (ceilTo (D : Set ℝ) t) ∧
      ∀ r ∈ D, bmSellUtil D q t r ≤ bmSellUtil D q t (ceilTo (D : Set ℝ) t)) ∧
    ((¬ ∃ d ∈ D, t ≤ d) → ∀ r ∈ D, bmSellUtil D q t r ≤ 0) := by
  classical
  constructor
  · rintro ⟨a,ha,hat⟩
    let upper := D.filter (t ≤ ·)
    have hne : upper.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hat⟩⟩
    let d := upper.min' hne
    have hd := Finset.mem_filter.mp (upper.min'_mem hne)
    have hmin : ∀ r ∈ D, t ≤ r → d ≤ r := fun r hr hrt => upper.min'_le r (Finset.mem_filter.mpr ⟨hr,hrt⟩)
    have hceil : ceilTo (D : Set ℝ) t = d :=
      (show IsLeast {z : ℝ | z ∈ D ∧ t ≤ z} d from ⟨hd, fun z hz => hmin z hz.1 hz.2⟩).csInf_eq
    rw [hceil]
    constructor
    · have h1 := hir d hd.1
      have h2 := mul_nonneg (sub_nonneg.mpr hd.2) (hn d hd.1)
      unfold bmSellUtil at *
      nlinarith only [h1,h2]
    · intro r hr
      by_cases hrd : d ≤ r
      · have h1 := hic d hd.1 r hr
        have h2 := mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr (hm hd.1 hr hrd))
        unfold bmSellUtil at *
        nlinarith only [h1,h2]
      · let lower := D.filter (· < d)
        have hu : lower.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,lt_of_not_ge hrd⟩⟩
        let s := lower.max' hu
        have hs := Finset.mem_filter.mp (lower.max'_mem hu)
        have hprev : ∀ z ∈ D, z < d → z ≤ s := fun z hz hdz => lower.le_max' z (Finset.mem_filter.mpr ⟨hz,hdz⟩)
        have hts : s ≤ t := le_of_not_ge fun hst => (not_le_of_gt hs.2) (hmin s hs.1 hst)
        have h1 := hic s hs.1 r hr
        rw [← bm_seller_adjacent D q hs.1 hd.1 hs.2 hprev] at h1
        have h2 := mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr (hm hr hd.1 (le_of_not_ge hrd)))
        unfold bmSellUtil at *
        nlinarith only [h1,h2]
  · intro h r hr
    let m := D.max' ⟨r,hr⟩
    have hmax : m ∈ D := D.max'_mem _
    have htm : m ≤ t := le_of_not_ge fun hmt => h ⟨m,hmax,hmt⟩
    have hempty : {z : ℝ | z ∈ D ∧ m < z} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => (not_le_of_gt hz.2) (D.le_max' _ hz.1)
    have hz : bmSellUtil D q m m = 0 := by
      simp [bmSellUtil,sellerEnvelopePay,sellerRent,D.finite_toSet,hempty]
    have h1 := hic m hmax r hr
    rw [hz] at h1
    have h2 := mul_nonneg (sub_nonneg.mpr htm) (hn r hr)
    unfold bmSellUtil at *
    nlinarith only [h1,h2]

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

theorem bm_interimXB_nonneg (A : Mechanism J) (i : B) (r : ℝ) : 0 ≤ A.interimXB i r :=
  integral_nonneg fun _ => tsum_nonneg fun _ => ENNReal.toReal_nonneg

theorem bm_interimXS_nonneg (A : Mechanism J) (j : S) (r : ℝ) : 0 ≤ A.interimXS j r :=
  integral_nonneg fun _ => tsum_nonneg fun _ => ENNReal.toReal_nonneg

theorem bm_ic_monoB (A : Mechanism J) (D : B ⊕ S → Set ℝ) (hic : A.IsBICOn D) (i : B) :
    MonotoneOn (A.interimXB i) (D (.inl i)) := by
  intro d hd r hr h
  rcases h.eq_or_lt with h|h
  · simp [h]
  by_contra! hq
  have a := hic.1 i d hd r hr
  have b := hic.1 i r hr d hd
  unfold Mechanism.utilB at a b
  nlinarith only [a,b,mul_pos (sub_pos.mpr h) (sub_pos.mpr hq)]

theorem bm_ic_antiS (A : Mechanism J) (D : B ⊕ S → Set ℝ) (hic : A.IsBICOn D) (j : S) :
    AntitoneOn (A.interimXS j) (D (.inr j)) := by
  intro d hd r hr h
  rcases h.eq_or_lt with h|h
  · simp [h]
  by_contra! hq
  have a := hic.2 j d hd r hr
  have b := hic.2 j r hr d hd
  unfold Mechanism.utilS at a b
  nlinarith only [a,b,mul_pos (sub_pos.mpr h) (sub_pos.mpr hq)]

theorem bm_intpayB (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (i : B)
    (r : ℝ) (hr : r ∈ D (.inl i)) :
    A.interimPayB i r = buyerEnvelopePay (D (.inl i)) (A.interimXB i) r := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (J.sellerLaw j) := hJ.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have hupdate : ∀ᵐ θ ∂typeMeasure J, updateBuyer θ i r ∈ domainProfiles D := by
    filter_upwards [hdom] with θ varθ
    refine ⟨?_,varθ.2⟩
    intro k
    by_cases h : k = i
    · subst k
      simpa [updateBuyer] using hr
    · simpa [updateBuyer,Function.update_of_ne h] using varθ.1 k
  unfold Mechanism.interimPayB
  calc
    _ = ∫ _ : Profile B S, buyerEnvelopePay (D (.inl i)) (A.interimXB i) r ∂typeMeasure J := by
      apply integral_congr_ae
      filter_upwards [hupdate] with θ hθ
      simpa [updateBuyer] using (henv _ hθ).1 i
    _ = _ := by simp

theorem bm_buyer_response (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (i : B) (G : Finset ℝ) (he : D (.inl i) = (G : Set ℝ)) (t : ℝ) :
    ((∃ d ∈ G, d ≤ t) → 0 ≤ A.utilB i t (floorTo (G : Set ℝ) t) ∧
      ∀ r ∈ G, A.utilB i t r ≤ A.utilB i t (floorTo (G : Set ℝ) t)) ∧
    ((¬ ∃ d ∈ G, d ≤ t) → ∀ r ∈ G, A.utilB i t r ≤ 0) := by
  classical
  have hn (z) (hz : z ∈ G) : z ∈ D (.inl i) := he ▸ hz
  have huv (v r) (hr : r ∈ G) : A.utilB i v r = bmBuyUtil G (A.interimXB i) v r := by
    simp only [Mechanism.utilB, bmBuyUtil, bm_intpayB hJ D hdom A henv i r (hn r hr), he]
  have g := bm_floor_menu G (A.interimXB i) (fun z _ => bm_interimXB_nonneg A i z)
    (he ▸ bm_ic_monoB A D hic i)
    (fun d hd r hr => by simpa only [← huv d r hr, ← huv d d hd] using hic.1 i d (hn d hd) r (hn r hr))
    (fun d hd => by simpa only [← huv d d hd] using hir.1 i d (hn d hd)) t
  constructor
  · intro h
    have hmem : floorTo (G : Set ℝ) t ∈ G := by
      let Q := G.filter (fun d => d ≤ t)
      have hQ : Q.Nonempty := by obtain ⟨d,hd,ht⟩ := h; exact ⟨d,Finset.mem_filter.mpr ⟨hd,ht⟩⟩
      let m := Q.max' hQ
      have hm := Finset.mem_filter.mp (Q.max'_mem hQ)
      have hgate : floorTo (G : Set ℝ) t = m :=
        (show IsGreatest {d : ℝ | d ∈ G ∧ d ≤ t} m from
          ⟨hm,fun d hd => Q.le_max' d (Finset.mem_filter.mpr hd)⟩).csSup_eq
      exact hgate ▸ hm.1
    exact ⟨(huv _ _ hmem).symm ▸ (g.1 h).1,fun r hr => by simpa only [huv t r hr,huv t _ hmem] using (g.1 h).2 r hr⟩
  · intro h r hr
    simpa only [huv t r hr] using g.2 h r hr

theorem bm_intpayS (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (i : S)
    (r : ℝ) (hr : r ∈ D (.inr i)) :
    A.interimPayS i r = sellerEnvelopePay (D (.inr i)) (A.interimXS i) r := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (J.sellerLaw j) := hJ.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have hupdate : ∀ᵐ θ ∂typeMeasure J, updateSeller θ i r ∈ domainProfiles D := by
    filter_upwards [hdom] with θ varθ
    refine ⟨varθ.1,?_⟩
    intro k
    by_cases h : k = i
    · subst k
      simpa [updateSeller] using hr
    · simpa [updateSeller,Function.update_of_ne h] using varθ.2 k
  unfold Mechanism.interimPayS
  calc
    _ = ∫ _ : Profile B S, sellerEnvelopePay (D (.inr i)) (A.interimXS i) r ∂typeMeasure J := by
      apply integral_congr_ae
      filter_upwards [hupdate] with θ hθ
      simpa [updateSeller] using (henv _ hθ).2 i
    _ = _ := by simp

theorem bm_seller_response (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (i : S) (G : Finset ℝ) (he : D (.inr i) = (G : Set ℝ)) (t : ℝ) :
    ((∃ d ∈ G, t ≤ d) → 0 ≤ A.utilS i t (ceilTo (G : Set ℝ) t) ∧
      ∀ r ∈ G, A.utilS i t r ≤ A.utilS i t (ceilTo (G : Set ℝ) t)) ∧
    ((¬ ∃ d ∈ G, t ≤ d) → ∀ r ∈ G, A.utilS i t r ≤ 0) := by
  classical
  have hn (z) (hz : z ∈ G) : z ∈ D (.inr i) := he ▸ hz
  have huv (v r) (hr : r ∈ G) : A.utilS i v r = bmSellUtil G (A.interimXS i) v r := by
    simp only [Mechanism.utilS, bmSellUtil, bm_intpayS hJ D hdom A henv i r (hn r hr), he]
  have g := bm_ceil_menu G (A.interimXS i) (fun z _ => bm_interimXS_nonneg A i z)
    (he ▸ bm_ic_antiS A D hic i)
    (fun d hd r hr => by simpa only [← huv d r hr, ← huv d d hd] using hic.2 i d (hn d hd) r (hn r hr))
    (fun d hd => by simpa only [← huv d d hd] using hir.2 i d (hn d hd)) t
  constructor
  · intro h
    have hmem : ceilTo (G : Set ℝ) t ∈ G := by
      let Q := G.filter (fun d => t ≤ d)
      have hQ : Q.Nonempty := by obtain ⟨d,hd,ht⟩ := h; exact ⟨d,Finset.mem_filter.mpr ⟨hd,ht⟩⟩
      let m := Q.min' hQ
      have hm := Finset.mem_filter.mp (Q.min'_mem hQ)
      have hgate : ceilTo (G : Set ℝ) t = m :=
        (show IsLeast {d : ℝ | d ∈ G ∧ t ≤ d} m from
          ⟨hm,fun d hd => Q.min'_le d (Finset.mem_filter.mpr hd)⟩).csInf_eq
      exact hgate ▸ hm.1
    exact ⟨(huv _ _ hmem).symm ▸ (g.1 h).1,fun r hr => by simpa only [huv t r hr,huv t _ hmem] using (g.1 h).2 r hr⟩
  · intro h r hr
    simpa only [huv t r hr] using g.2 h r hr

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

def bm4Domain (l u : ℝ) (d : Set ℝ) := (d.Finite ∧ l ∈ d ∧ u ∈ d ∧ d ⊆ Icc l u) ∨ d = Icc l u

theorem b4end {l u : ℝ} (hlu : l ≤ u) {d : Set ℝ} (hd : bm4Domain l u d) :
    l ∈ d ∧ u ∈ d ∧ d ⊆ Icc l u := by
  rcases hd with h|rfl
  · exact h.2
  · exact ⟨left_mem_Icc.mpr hlu,right_mem_Icc.mpr hlu,Subset.rfl⟩

theorem b4ClipMem (l u : ℝ) (hlu : l ≤ u) (t : ℝ) : proj l u t ∈ Icc l u :=
  ⟨le_max_left _ _,max_le hlu (min_le_left _ _)⟩

theorem b4BuyerRound {B S : Type*} (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (i : B) :
    Measurable (roundMap l u D (.inl i)) ∧ ∀ t,
      roundMap l u D (.inl i) t ∈ D (.inl i) ∧ roundMap l u D (.inl i) t ≤ proj l u t := by
  classical
  have he := b4end hlu (hD (.inl i))
  have hm : Measurable (proj l u) := by unfold proj; fun_prop
  by_cases hf : (D (.inl i)).Finite
  · let G := hf.toFinset
    have hd : D (.inl i) = (G : Set ℝ) := hf.coe_toFinset.symm
    have heq : roundMap l u D (.inl i) = floorTo (G : Set ℝ) ∘ proj l u := by
      funext t; simp only [roundMap,hd,if_pos G.finite_toSet,Function.comp_apply]
    rw [heq]
    refine ⟨(bm_meas_floor G).comp hm, ?_⟩
    intro t
    have hx : ∃ g ∈ G, g ≤ proj l u t := ⟨l,hf.mem_toFinset.mpr he.1,(b4ClipMem l u hlu t).1⟩
    exact ⟨hf.mem_toFinset.mp (bm_floor_grid G _ hx), bm_floor_le G _ hx⟩
  · have hd := (hD (.inl i)).resolve_left fun h => hf h.1
    have heq : roundMap l u D (.inl i) = proj l u := by
      funext t; simp only [roundMap,if_neg hf]
    rw [heq,hd]
    exact ⟨hm,fun t => ⟨b4ClipMem l u hlu t,le_rfl⟩⟩

theorem b4SellerRound {B S : Type*} (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (j : S) :
    Measurable (roundMap l u D (.inr j)) ∧ ∀ t,
      roundMap l u D (.inr j) t ∈ D (.inr j) ∧ proj l u t ≤ roundMap l u D (.inr j) t := by
  classical
  have he := b4end hlu (hD (.inr j))
  have hm : Measurable (proj l u) := by unfold proj; fun_prop
  by_cases hf : (D (.inr j)).Finite
  · let G := hf.toFinset
    have hd : D (.inr j) = (G : Set ℝ) := hf.coe_toFinset.symm
    have heq : roundMap l u D (.inr j) = ceilTo (G : Set ℝ) ∘ proj l u := by
      funext t; simp only [roundMap,hd,if_pos G.finite_toSet,Function.comp_apply]
    rw [heq]
    refine ⟨(bm_meas_ceil G).comp hm,?_⟩
    intro t
    let F := G.filter (proj l u t ≤ ·)
    have hn : F.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr he.2.1,(b4ClipMem l u hlu t).2⟩⟩
    have hmin := Finset.mem_filter.mp (F.min'_mem hn)
    have heq : ceilTo (G : Set ℝ) (proj l u t) = F.min' hn :=
      IsLeast.csInf_eq ⟨hmin,fun z hz => F.min'_le z (Finset.mem_filter.mpr hz)⟩
    change ceilTo (G : Set ℝ) (proj l u t) ∈ D (.inr j) ∧ proj l u t ≤ ceilTo (G : Set ℝ) (proj l u t)
    rw [heq]
    exact ⟨hf.mem_toFinset.mp hmin.1,hmin.2⟩
  · have hd := (hD (.inr j)).resolve_left fun h => hf h.1
    have heq : roundMap l u D (.inr j) = proj l u := by
      funext t; simp only [roundMap,if_neg hf]
    rw [heq,hd]
    exact ⟨hm,fun t => ⟨b4ClipMem l u hlu t,le_rfl⟩⟩

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

private theorem bm_chord_bounds (D : Finset ℝ) (q u : ℝ → ℝ)
    (hm : MonotoneOn q (D : Set ℝ))
    (hadj : ∀ a ∈ D, ∀ b ∈ D, a < b → (∀ k ∈ D, a < k → b ≤ k) →
      (b-a)*q a ≤ u b-u a ∧ u b-u a ≤ (b-a)*q b)
    (a : ℝ) (ha : a ∈ D) (b : ℝ) (hb : b ∈ D) (hab : a ≤ b) :
    (b-a)*q a ≤ u b-u a ∧ u b-u a ≤ (b-a)*q b := by
  classical
  let P (t : ℝ) := D.filter (· < t)
  suffices h : ∀ n t, (P t).card = n → t ∈ D → a ≤ t →
      (t-a)*q a ≤ u t-u a ∧ u t-u a ≤ (t-a)*q t from h _ _ rfl hb hab
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht hD hat
    rcases hat.lt_or_eq with hlt|rfl
    · have hP : (P t).Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hlt⟩⟩
      let k := (P t).max' hP
      have hk : k ∈ P t := Finset.max'_mem _ _
      have hkD := Finset.mem_filter.mp hk
      have hak : a ≤ k := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨ha,hlt⟩)
      have hnext : ∀ z ∈ D, k < z → t ≤ z := by
        intro z hz hkz
        by_contra! hzt
        exact hkz.not_ge (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hz,hzt⟩))
      have hc : (P k).card < n := by
        rw [← ht]
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_of_subset (fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
          (Finset.mem_filter.mp hz).2.trans hkD.2⟩) |>.mpr
        exact ⟨k,hk,by simp [P]⟩
      obtain ⟨hl,hu⟩ := ih _ hc k rfl hkD.1 hak
      obtain ⟨hl',hu'⟩ := hadj k hkD.1 t hD hkD.2 hnext
      have hqa := mul_le_mul_of_nonneg_left (hm ha hkD.1 hak) (sub_nonneg.mpr hkD.2.le)
      have hqb := mul_le_mul_of_nonneg_left (hm hkD.1 hD hkD.2.le) (sub_nonneg.mpr hak)
      exact ⟨by nlinarith only [hl,hl',hqa],by nlinarith only [hu,hu',hqb]⟩
    · simp

theorem bm_finite_buyer_ic (D : Finset ℝ) (q : ℝ → ℝ) (hm : MonotoneOn q (D : Set ℝ))
    (t : ℝ) (ht : t ∈ D) (r : ℝ) (hr : r ∈ D) :
    bmBuyUtil D q t r ≤ bmBuyUtil D q t t := by
  let u (v : ℝ) := bmBuyUtil D q v v
  have ha (a) (ha : a ∈ D) (b) (hb : b ∈ D) (lt : a < b) (h : ∀ k ∈ D, a < k → b ≤ k) :
      (b-a)*q a ≤ u b-u a ∧ u b-u a ≤ (b-a)*q b := by
    have h1 := bm_buyer_adjacent D q ha hb lt h
    have h2 := mul_le_mul_of_nonneg_left (hm ha hb lt.le) (sub_nonneg.mpr lt.le)
    unfold u bmBuyUtil at *
    constructor <;> nlinarith only [h1,h2]
  rcases le_total r t with h|h
  · have h1 := (bm_chord_bounds D q u hm ha r hr t ht h).1
    unfold u bmBuyUtil at *
    nlinarith only [h1]
  · have h1 := (bm_chord_bounds D q u hm ha t ht r hr h).2
    unfold u bmBuyUtil at *
    nlinarith only [h1]

theorem bm_finite_seller_ic (D : Finset ℝ) (q : ℝ → ℝ) (hm : AntitoneOn q (D : Set ℝ))
    (t : ℝ) (ht : t ∈ D) (r : ℝ) (hr : r ∈ D) :
    bmSellUtil D q t r ≤ bmSellUtil D q t t := by
  let u (v : ℝ) := bmSellUtil D q v v
  let g (v : ℝ) := -q v
  have hg : MonotoneOn g (D : Set ℝ) := fun _ ha _ hb h => neg_le_neg (hm ha hb h)
  have ha (a) (ha : a ∈ D) (b) (hb : b ∈ D) (lt : a < b) (h : ∀ k ∈ D, a < k → b ≤ k) :
      (b-a)*g a ≤ u b-u a ∧ u b-u a ≤ (b-a)*g b := by
    have hp : ∀ z ∈ D, z < b → z ≤ a := by
      intro z hz hz'
      exact le_of_not_gt (fun haz => hz'.not_ge (h z hz haz))
    have h1 := bm_seller_adjacent D q ha hb lt hp
    have h2 := mul_le_mul_of_nonneg_left (hg ha hb lt.le) (sub_nonneg.mpr lt.le)
    unfold u g bmSellUtil at *
    constructor <;> nlinarith only [h1,h2]
  rcases le_total r t with h|h
  · have h1 := (bm_chord_bounds D g u hg ha r hr t ht h).1
    unfold u g bmSellUtil at *
    nlinarith only [h1]
  · have h1 := (bm_chord_bounds D g u hg ha t ht r hr h).2
    unfold u g bmSellUtil at *
    nlinarith only [h1]

end BilatMatch
end

section
open MeasureTheory
namespace BilatMatch

theorem bm_finite_buyer_ir (D : Finset ℝ) (q : ℝ → ℝ) (hm : MonotoneOn q (D : Set ℝ))
    (hn : ∀ t, 0 ≤ q t) (t : ℝ) (ht : t ∈ D) : 0 ≤ bmBuyUtil D q t t := by
  classical
  let a := D.min' ⟨t,ht⟩
  have ha : a ∈ D := D.min'_mem _
  have hl : a ≤ t := D.min'_le t ht
  have he : {x : ℝ | x ∈ D ∧ x < a} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x h => h.2.not_ge (D.min'_le x h.1))
  have hbase : buyerRent (D : Set ℝ) q a = 0 := by simp [buyerRent,D.finite_toSet,he]
  have hbest := bm_finite_buyer_ic D q hm t ht a ha
  unfold bmBuyUtil buyerEnvelopePay at *
  nlinarith only [hbest,hbase,mul_nonneg (sub_nonneg.mpr hl) (hn a)]

theorem bm_finite_seller_ir (D : Finset ℝ) (q : ℝ → ℝ) (hm : AntitoneOn q (D : Set ℝ))
    (hn : ∀ t, 0 ≤ q t) (t : ℝ) (ht : t ∈ D) : 0 ≤ bmSellUtil D q t t := by
  classical
  let a := D.max' ⟨t,ht⟩
  have ha : a ∈ D := D.max'_mem _
  have hl : t ≤ a := D.le_max' t ht
  have he : {x : ℝ | x ∈ D ∧ a < x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x h => h.2.not_ge (D.le_max' x h.1))
  have hbase : sellerRent (D : Set ℝ) q a = 0 := by simp [sellerRent,D.finite_toSet,he]
  have hbest := bm_finite_seller_ic D q hm t ht a ha
  unfold bmSellUtil sellerEnvelopePay at *
  nlinarith only [hbest,hbase,mul_nonneg (sub_nonneg.mpr hl) (hn a)]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

private theorem bmIntervalChord {l u : ℝ} {q : ℝ → ℝ} (hm : MonotoneOn q (Icc l u))
    {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a ≤ b) :
    (b-a) * q a ≤ ∫ t in a..b, q t ∧ (∫ t in a..b, q t) ≤ (b-a) * q b := by
  have hInt := (hm.mono (uIcc_subset_Icc ha hb)).intervalIntegrable (μ:=volume)
  have h₁ := intervalIntegral.integral_mono_on (f := fun _ => q a) (g := q) hab intervalIntegrable_const hInt
    (fun t ht => hm ha ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ ht.1)
  have h₂ := intervalIntegral.integral_mono_on (f := q) (g := fun _ => q b) hab hInt intervalIntegrable_const
    (fun t ht => hm ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ hb ht.2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using And.intro h₁ h₂

private theorem bmIntervalAntiChord {l u : ℝ} {q : ℝ → ℝ} (hm : AntitoneOn q (Icc l u))
    {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a ≤ b) :
    (b-a) * q b ≤ ∫ t in a..b, q t ∧ (∫ t in a..b, q t) ≤ (b-a) * q a := by
  have h := bmIntervalChord (q:=fun t => -q t) (fun _ ha _ hb h => neg_le_neg (hm ha hb h)) ha hb hab
  simp only [intervalIntegral.integral_neg] at h
  exact ⟨by nlinarith only [h.2], by nlinarith only [h.1]⟩

theorem bm_interval_buyer_ic {l u : ℝ} (hlu : l < u) (q : ℝ → ℝ) (hm : MonotoneOn q (Icc l u))
    (t r : ℝ) (ht : t ∈ Icc l u) (hr : r ∈ Icc l u) :
    t*q r - buyerEnvelopePay (Icc l u) q r ≤ t*q t - buyerEnvelopePay (Icc l u) q t := by
  simp only [buyerEnvelopePay,buyerRent,if_neg (Icc_infinite hlu).not_finite,csInf_Icc hlu.le]
  have hInt {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
      IntervalIntegrable q volume a b := (hm.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hl : l ∈ Icc l u := left_mem_Icc.mpr hlu.le
  rcases le_total r t with h|h
  · have hc := (bmIntervalChord hm hr ht h).1
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt hl hr) (hInt hr ht)
    nlinarith only [hc,hadd]
  · have hc := (bmIntervalChord hm ht hr h).2
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt hl ht) (hInt ht hr)
    nlinarith only [hc,hadd]

theorem bm_interval_seller_ic {l u : ℝ} (hlu : l < u) (q : ℝ → ℝ) (hm : AntitoneOn q (Icc l u))
    (t r : ℝ) (ht : t ∈ Icc l u) (hr : r ∈ Icc l u) :
    -(t*q r) - sellerEnvelopePay (Icc l u) q r ≤ -(t*q t) - sellerEnvelopePay (Icc l u) q t := by
  simp only [sellerEnvelopePay,sellerRent,if_neg (Icc_infinite hlu).not_finite,csSup_Icc hlu.le]
  have hInt {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
      IntervalIntegrable q volume a b := (hm.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hu : u ∈ Icc l u := right_mem_Icc.mpr hlu.le
  rcases le_total r t with h|h
  · have hc := (bmIntervalAntiChord hm hr ht h).2
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt hr ht) (hInt ht hu)
    nlinarith only [hc,hadd]
  · have hc := (bmIntervalAntiChord hm ht hr h).1
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt ht hr) (hInt hr hu)
    nlinarith only [hc,hadd]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

/-- On each auxiliary domain, normalized envelope transfers and monotone interim allocations
implement truthfulness and nonnegative truthful utility. -/
theorem bm_normalized_ic_ir (hJ : J.IsValid) (l u : ℝ) (hlu : l ≤ u)
    (D : B ⊕ S → Set ℝ) (hD : ∀ z, (D z).Finite ∨ D z = Icc l u)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D)
    (hmB : ∀ i, MonotoneOn (A.interimXB i) (D (.inl i)))
    (hmS : ∀ j, AntitoneOn (A.interimXS j) (D (.inr j))) :
    A.IsBICOn D ∧ A.IsIIROn D := by
  classical
  have hb (i : B) (t r : ℝ) (ht : t ∈ D (.inl i)) (hr : r ∈ D (.inl i)) :
      A.utilB i t r ≤ A.utilB i t t ∧ 0 ≤ A.utilB i t t := by
    simp only [Mechanism.utilB,bm_intpayB hJ D hdom A henv i r hr,bm_intpayB hJ D hdom A henv i t ht]
    by_cases hf : (D (.inl i)).Finite
    · let G := hf.toFinset
      have he : D (.inl i) = (G : Set ℝ) := hf.coe_toFinset.symm
      have ht' : t ∈ G := hf.mem_toFinset.mpr ht
      have hr' : r ∈ G := hf.mem_toFinset.mpr hr
      rw [he]
      exact ⟨bm_finite_buyer_ic G _ (he ▸ hmB i) t ht' r hr',
        bm_finite_buyer_ir G _ (he ▸ hmB i) (bm_interimXB_nonneg A i) t ht'⟩
    · have he := (hD (.inl i)).resolve_left hf
      have lt : l < u := hlu.lt_of_ne (fun h => hf (by simpa [he,h] using (Set.finite_singleton u)))
      rw [he]
      refine ⟨bm_interval_buyer_ic lt _ (he ▸ hmB i) t r (he ▸ ht) (he ▸ hr),?_⟩
      simp only [buyerEnvelopePay,buyerRent,if_neg (Icc_infinite lt).not_finite,csInf_Icc hlu,sub_sub_cancel]
      exact intervalIntegral.integral_nonneg_of_forall (show t ∈ Icc l u from he ▸ ht).1 (bm_interimXB_nonneg A i)
  have hs (j : S) (t r : ℝ) (ht : t ∈ D (.inr j)) (hr : r ∈ D (.inr j)) :
      A.utilS j t r ≤ A.utilS j t t ∧ 0 ≤ A.utilS j t t := by
    simp only [Mechanism.utilS,bm_intpayS hJ D hdom A henv j r hr,bm_intpayS hJ D hdom A henv j t ht]
    by_cases hf : (D (.inr j)).Finite
    · let G := hf.toFinset
      have he : D (.inr j) = (G : Set ℝ) := hf.coe_toFinset.symm
      have ht' : t ∈ G := hf.mem_toFinset.mpr ht
      have hr' : r ∈ G := hf.mem_toFinset.mpr hr
      rw [he]
      exact ⟨bm_finite_seller_ic G _ (he ▸ hmS j) t ht' r hr',
        bm_finite_seller_ir G _ (he ▸ hmS j) (bm_interimXS_nonneg A j) t ht'⟩
    · have he := (hD (.inr j)).resolve_left hf
      have lt : l < u := hlu.lt_of_ne (fun h => hf (by simpa [he,h] using (Set.finite_singleton u)))
      rw [he]
      refine ⟨bm_interval_seller_ic lt _ (he ▸ hmS j) t r (he ▸ ht) (he ▸ hr),?_⟩
      simp only [sellerEnvelopePay,sellerRent,if_neg (Icc_infinite lt).not_finite,csSup_Icc hlu,sub_sub_cancel]
      exact intervalIntegral.integral_nonneg_of_forall (show t ∈ Icc l u from he ▸ ht).2 (bm_interimXS_nonneg A j)
  exact ⟨⟨fun i t ht r hr => (hb i t r ht hr).1,fun j t ht r hr => (hs j t r ht hr).1⟩,
    fun i t ht => (hb i t t ht ht).2,fun j t ht => (hs j t t ht ht).2⟩
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

private theorem b4_buyer_end {l u : ℝ} {d : Set ℝ} (hlu : l ≤ u) (hd : bm4Domain l u d) (q : ℝ → ℝ) :
    buyerEnvelopePay d q l = l * q l := by
  classical
  unfold buyerEnvelopePay buyerRent
  by_cases hf : d.Finite
  · have he : {x : ℝ | x ∈ d ∧ x < l} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x h => h.2.not_ge ((b4end hlu hd).2.2 h.1).1)
    simp [hf,he]
  · have he := hd.resolve_left fun h => hf h.1
    rw [if_neg hf,he]
    simp only [csInf_Icc hlu,intervalIntegral.integral_same,sub_zero]

private theorem b4_seller_end {l u : ℝ} {d : Set ℝ} (hlu : l ≤ u) (hd : bm4Domain l u d) (q : ℝ → ℝ) :
    sellerEnvelopePay d q u = -(u * q u) := by
  classical
  unfold sellerEnvelopePay sellerRent
  by_cases hf : d.Finite
  · have he : {x : ℝ | x ∈ d ∧ u < x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x h => h.2.not_ge ((b4end hlu hd).2.2 h.1).2)
    simp [hf,he]
  · have he := hd.resolve_left fun h => hf h.1
    rw [if_neg hf,he]
    simp only [csSup_Icc hlu,intervalIntegral.integral_same,sub_zero]

theorem b4BuyerValid (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ) (hD : ∀ z, bm4Domain l u (D z))
    (hJ : J.IsValid) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (i : B) (t : ℝ) :
    (l ≤ t → 0 ≤ A.utilB i t (roundMap l u D (.inl i) t) ∧
      ∀ r ∈ D (.inl i), A.utilB i t r ≤ A.utilB i t (roundMap l u D (.inl i) t)) ∧
    (t < l → (∀ r ∈ D (.inl i), A.utilB i t r ≤ 0) ∧
      (roundMap l u D (.inl i) t = l) ∧
      A.utilB i t l = (t-l) * A.interimXB i l) := by
  classical
  let d := D (.inl i)
  have h := b4end hlu (hD (.inl i))
  constructor
  · intro ht
    by_cases hf : d.Finite
    · let G := hf.toFinset
      have he : D (.inl i) = (G : Set ℝ) := hf.coe_toFinset.symm
      have htG : ∃ g ∈ G, g ≤ t := ⟨l,hf.mem_toFinset.mpr h.1,ht⟩
      have hh := (bm_buyer_response hJ D hdom A henv hic hir i G he t).1 htG
      have hfl : floorTo (G : Set ℝ) t = roundMap l u D (.inl i) t := by
        simp only [roundMap,he,if_pos G.finite_toSet]
        unfold floorTo
        congr 1
        ext x
        simp only [Set.mem_ofPred_eq, Finset.mem_coe]
        constructor
        · rintro ⟨hxG,hxt⟩
          exact ⟨hxG,le_trans (le_min ((h.2.2 (hf.mem_toFinset.mp hxG)).2) hxt) (le_max_right _ _)⟩
        · rintro ⟨hxG,hxp⟩
          exact ⟨hxG,hxp.trans (max_le ht (min_le_right _ _))⟩
      rw [← hfl,he]
      exact hh
    · have he := (hD (.inl i)).resolve_left (fun h => hf h.1)
      rw [show roundMap l u D (.inl i) t = proj l u t by unfold roundMap; exact if_neg hf]
      by_cases hu : t ≤ u
      · rw [show proj l u t = t by simp [proj,min_eq_right hu,max_eq_right ht]]
        have hd : t ∈ D (.inl i) := he ▸ (show t ∈ Icc l u from ⟨ht,hu⟩)
        exact ⟨hir.1 i t hd,hic.1 i t hd⟩
      · have hut := le_of_not_ge hu
        rw [show proj l u t = u by simp [proj,min_eq_left hut,max_eq_right hlu]]
        have hh := hir.1 i u h.2.1
        constructor
        · unfold Mechanism.utilB at *
          nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hut) (bm_interimXB_nonneg A i u)]
        · intro r hr
          have hic' := hic.1 i u h.2.1 r hr
          have hm := bm_ic_monoB A D hic i hr h.2.1 (h.2.2 hr).2
          unfold Mechanism.utilB at *
          nlinarith only [hic',mul_nonneg (sub_nonneg.mpr hut) (sub_nonneg.mpr hm)]
  · intro ht
    have he : proj l u t = l := max_eq_left ((min_le_right _ _).trans ht.le)
    obtain ⟨hm,hs⟩ := (b4BuyerRound l u hlu D hD i).2 t
    have hrl : roundMap l u D (.inl i) t = l := le_antisymm (hs.trans_eq he) (h.2.2 hm).1
    have hp := (bm_intpayB hJ D hdom A henv i l h.1).trans (b4_buyer_end hlu (hD (.inl i)) _)
    refine ⟨?_,hrl,by unfold Mechanism.utilB; rw [hp]; ring⟩
    intro r hr
    have hl := hic.1 i l h.1 r hr
    unfold Mechanism.utilB at *
    rw [hp] at hl
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr ht.le) (bm_interimXB_nonneg A i r)]

theorem b4SellerValid (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ) (hD : ∀ z, bm4Domain l u (D z))
    (hJ : J.IsValid) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (j : S) (t : ℝ) :
    (t ≤ u → 0 ≤ A.utilS j t (roundMap l u D (.inr j) t) ∧
      ∀ r ∈ D (.inr j), A.utilS j t r ≤ A.utilS j t (roundMap l u D (.inr j) t)) ∧
    (u < t → (∀ r ∈ D (.inr j), A.utilS j t r ≤ 0) ∧
      (roundMap l u D (.inr j) t = u) ∧
      A.utilS j t u = (u-t) * A.interimXS j u) := by
  classical
  let d := D (.inr j)
  have h := b4end hlu (hD (.inr j))
  constructor
  · intro ht
    by_cases hf : d.Finite
    · let G := hf.toFinset
      have he : D (.inr j) = (G : Set ℝ) := hf.coe_toFinset.symm
      have htG : ∃ g ∈ G, t ≤ g := ⟨u,hf.mem_toFinset.mpr h.2.1,ht⟩
      have hh := (bm_seller_response hJ D hdom A henv hic hir j G he t).1 htG
      have hfl : ceilTo (G : Set ℝ) t = roundMap l u D (.inr j) t := by
        simp only [roundMap,he,if_pos G.finite_toSet]
        unfold ceilTo
        congr 1
        ext x
        simp only [Set.mem_ofPred_eq, Finset.mem_coe]
        constructor
        · rintro ⟨hxG,hxt⟩
          exact ⟨hxG,max_le ((h.2.2 (hf.mem_toFinset.mp hxG)).1) ((min_le_right _ _).trans hxt)⟩
        · rintro ⟨hxG,hxp⟩
          exact ⟨hxG,(le_trans (le_min ht le_rfl) (le_max_right _ _)).trans hxp⟩
      rw [← hfl,he]
      exact hh
    · have he := (hD (.inr j)).resolve_left (fun h => hf h.1)
      rw [show roundMap l u D (.inr j) t = proj l u t by unfold roundMap; exact if_neg hf]
      by_cases hl : l ≤ t
      · rw [show proj l u t = t by simp [proj,min_eq_right ht,max_eq_right hl]]
        have hd : t ∈ D (.inr j) := he ▸ (show t ∈ Icc l u from ⟨hl,ht⟩)
        exact ⟨hir.2 j t hd,hic.2 j t hd⟩
      · have htl := le_of_not_ge hl
        rw [show proj l u t = l by simp [proj,min_eq_right ht,max_eq_left htl]]
        have hh := hir.2 j l h.1
        constructor
        · unfold Mechanism.utilS at *
          nlinarith only [hh,mul_nonneg (sub_nonneg.mpr htl) (bm_interimXS_nonneg A j l)]
        · intro r hr
          have hic' := hic.2 j l h.1 r hr
          have hm := bm_ic_antiS A D hic j h.1 hr (h.2.2 hr).1
          unfold Mechanism.utilS at *
          nlinarith only [hic',mul_nonneg (sub_nonneg.mpr htl) (sub_nonneg.mpr hm)]
  · intro ht
    have he : proj l u t = u := by simp [proj,min_eq_left ht.le,max_eq_right hlu]
    obtain ⟨hm,hs⟩ := (b4SellerRound l u hlu D hD j).2 t
    rw [he] at hs
    have hru : roundMap l u D (.inr j) t = u := le_antisymm (h.2.2 hm).2 hs
    have hp := (bm_intpayS hJ D hdom A henv j u h.2.1).trans (b4_seller_end hlu (hD (.inr j)) _)
    refine ⟨?_,hru,by unfold Mechanism.utilS; rw [hp]; ring⟩
    intro r hr
    have hl := hic.2 j u h.2.1 r hr
    unfold Mechanism.utilS at *
    rw [hp] at hl
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr ht.le) (bm_interimXS_nonneg A j r)]
end BilatMatch
end

section
open MeasureTheory

namespace BilatMatch.ReportTranslation
variable {B S : Type*} [Fintype B] [Fintype S] (T : ReportTranslation B S)
variable {I J : Market B S} (hI : I.IsValid) (hF : J.family = I.family) (A : Mechanism J)
  (hp : MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I) (typeMeasure J))
  (hact : ∀ᵐ θ ∂typeMeasure I, θ ∈ T.active)

private theorem integral_map_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {v : Measure X} {w : Measure Y} {m : X → Y} (hm : MeasurePreserving m v w)
    {f : X → ℝ} {g : Y → ℝ} (hg : Measurable g) (hfg : ∀ᵐ x ∂v, f x = g (m x)) :
    ∫ x, f x ∂v = ∫ y, g y ∂w := by
  rw [integral_congr_ae hfg, ← hm.map_eq, integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable]


include hp hact

open Classical in
theorem interimB (i : B) (r : ℝ) :
    (T.lift I J hI hF A).interimXB i r = (if r ∈ T.P i then A.interimXB i (T.f i r) else 0) ∧
    (T.lift I J hI hF A).interimPayB i r = (if r ∈ T.P i then A.interimPayB i (T.f i r) else 0) := by
  by_cases hr : r ∈ T.P i
  · simp only [if_pos hr]
    constructor
    · unfold Mechanism.interimXB
      apply integral_map_ae hp ((bm_meas_xB A i).comp (bm_meas_updateB i _))
      filter_upwards [hact] with θ hθ
      rw [T.xB_eq, if_pos ((T.updateB_active hθ i r).mpr hr), T.map_updateB]
      rfl
    · unfold Mechanism.interimPayB
      apply integral_map_ae hp ((A.pay_meas _).comp (bm_meas_updateB i _))
      filter_upwards [hact] with θ hθ
      rw [T.pay_eq, if_pos ((T.updateB_active hθ i r).mpr hr), T.map_updateB]
      rfl
  · simp only [if_neg hr]
    constructor
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.xB_eq hI hF A _ i).trans (if_neg fun hu => hr ((T.updateB_active hθ i r).mp hu))
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.pay_eq hI hF A _ _).trans (if_neg fun hu => hr ((T.updateB_active hθ i r).mp hu))

open Classical in
theorem utilB_eq (i : B) (t r : ℝ) :
    (T.lift I J hI hF A).utilB i t r = if r ∈ T.P i then A.utilB i t (T.f i r) else 0 := by
  obtain ⟨hx,hp'⟩ := T.interimB hI hF A hp hact i r
  by_cases h : r ∈ T.P i <;> simp [Mechanism.utilB, hx, hp', h]

open Classical in
theorem interimS (i : S) (r : ℝ) :
    (T.lift I J hI hF A).interimXS i r = (if r ∈ T.Q i then A.interimXS i (T.g i r) else 0) ∧
    (T.lift I J hI hF A).interimPayS i r = (if r ∈ T.Q i then A.interimPayS i (T.g i r) else 0) := by
  by_cases hr : r ∈ T.Q i
  · simp only [if_pos hr]
    constructor
    · unfold Mechanism.interimXS
      apply integral_map_ae hp ((bm_meas_xS A i).comp (bm_meas_updateS i _))
      filter_upwards [hact] with θ hθ
      rw [T.xS_eq, if_pos ((T.updateS_active hθ i r).mpr hr), T.map_updateS]
      rfl
    · unfold Mechanism.interimPayS
      apply integral_map_ae hp ((A.pay_meas _).comp (bm_meas_updateS i _))
      filter_upwards [hact] with θ hθ
      rw [T.pay_eq, if_pos ((T.updateS_active hθ i r).mpr hr), T.map_updateS]
      rfl
  · simp only [if_neg hr]
    constructor
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.xS_eq hI hF A _ i).trans (if_neg fun hu => hr ((T.updateS_active hθ i r).mp hu))
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.pay_eq hI hF A _ _).trans (if_neg fun hu => hr ((T.updateS_active hθ i r).mp hu))

open Classical in
theorem utilS_eq (i : S) (t r : ℝ) :
    (T.lift I J hI hF A).utilS i t r = if r ∈ T.Q i then A.utilS i t (T.g i r) else 0 := by
  obtain ⟨hx,hp'⟩ := T.interimS hI hF A hp hact i r
  by_cases h : r ∈ T.Q i <;> simp [Mechanism.utilS, hx, hp', h]

end BilatMatch.ReportTranslation
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I J : Market B S}

/-- Off-support reports opt out as a profile only in the bounded-prior construction. -/
noncomputable def b4T (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (full : Bool) : ReportTranslation B S where
  f := fun i => roundMap l u D (.inl i)
  g := fun j => roundMap l u D (.inr j)
  mf := fun i => (b4BuyerRound l u hlu D hD i).1
  mg := fun j => (b4SellerRound l u hlu D hD j).1
  P := fun _ => {t | full = true ∨ l ≤ t}
  Q := fun _ => {t | full = true ∨ t ≤ u}
  mP := fun _ => by cases full <;> simp; exact measurableSet_setOfPred.mp measurableSet_Ici
  mQ := fun _ => by cases full <;> simp; exact measurableSet_setOfPred.mp measurableSet_Iic

private theorem b4MenuOpt (m : ℝ → ℝ) (d : Set ℝ) (U : ℝ → ℝ → ℝ)
    (good active : ℝ → Prop) [DecidablePred active]
    (hd : ∀ r, m r ∈ d) (hg : ∀ t, good t → active t)
    (hw : ∀ t, good t → 0 ≤ U t (m t) ∧ ∀ z ∈ d, U t z ≤ U t (m t))
    (hl : ∀ t, ¬good t → ∀ z ∈ d, U t z ≤ 0)
    (hz : ∀ t, ¬good t → active t → U t (m t) = 0) :
    (∀ t r, (if active r then U t (m r) else 0) ≤ (if active t then U t (m t) else 0)) ∧
    ∀ t, 0 ≤ (if active t then U t (m t) else 0) := by
  constructor
  · intro t r
    by_cases h : good t
    · rw [if_pos (hg t h)]
      split_ifs with hr
      · exact (hw t h).2 _ (hd r)
      · exact (hw t h).1
    · have he : (if active t then U t (m t) else 0) = 0 := by split_ifs with hh; exact hz t h hh; rfl
      rw [he]
      split_ifs
      · exact hl t h _ (hd r)
      · rfl
  · intro t
    by_cases h : good t
    · rw [if_pos (hg t h)]; exact (hw t h).1
    · split_ifs with hh
      · rw [hz t h hh]
      · rfl

private theorem b4_xB_low (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (hpos : A.PosSurplusOn (domainProfiles D)) (i : B) : A.interimXB i l = 0 := by
  classical
  apply integral_eq_zero_of_ae
  filter_upwards [hdom] with θ hθ
  have hu : updateBuyer θ i l ∈ domainProfiles D := by
    refine ⟨?_,hθ.2⟩
    intro k; by_cases hk : k=i
    · subst k; simpa [updateBuyer] using (b4end hlu (hD (.inl i))).1
    · simpa [updateBuyer,Function.update_of_ne hk] using hθ.1 k
  have hz (j : S) : A.x (i,j) (updateBuyer θ i l) = 0 := by
    have he : {ω | (i,j) ∈ A.alloc (updateBuyer θ i l) ω} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have gp := hpos _ hu ω _ hω
      have hj := ((b4end hlu (hD (.inr j))).2.2 (hθ.2 j)).1
      simpa [updateBuyer, not_lt_of_ge hj] using gp
    simp [Mechanism.x,he]
  simp only [Mechanism.xB,hz,tsum_zero,Pi.zero_apply]

private theorem b4_xS_high (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (hpos : A.PosSurplusOn (domainProfiles D)) (j : S) : A.interimXS j u = 0 := by
  classical
  apply integral_eq_zero_of_ae
  filter_upwards [hdom] with θ hθ
  have hu : updateSeller θ j u ∈ domainProfiles D := by
    refine ⟨hθ.1,?_⟩
    intro k; by_cases hk : k=j
    · subst k; simpa [updateSeller] using (b4end hlu (hD (.inr j))).2.1
    · simpa [updateSeller,Function.update_of_ne hk] using hθ.2 k
  have hz (i : B) : A.x (i,j) (updateSeller θ j u) = 0 := by
    have he : {ω | (i,j) ∈ A.alloc (updateSeller θ j u) ω} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have gp := hpos _ hu ω _ hω
      have hi := ((b4end hlu (hD (.inl i))).2.2 (hθ.1 i)).2
      simpa [updateSeller, not_lt_of_ge hi] using gp
    simp [Mechanism.x,he]
  simp only [Mechanism.xS,hz,tsum_zero,Pi.zero_apply]

theorem b4LiftIC (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (full : Bool) (hI : I.IsValid) (hJ : J.IsValid)
    (hF : J.family = I.family) (A : Mechanism J) (henv : A.IsNormalizedEnvelope D)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (hpos : full = true → A.PosSurplusOn (domainProfiles D))
    (hp : MeasurePreserving (bmMapProfile (b4T l u hlu D hD full).f (b4T l u hlu D hD full).g) (typeMeasure I) (typeMeasure J))
    (hact : ∀ᵐ θ ∂typeMeasure I, θ ∈ (b4T l u hlu D hD full).active) :
    let A' := (b4T l u hlu D hD full).lift I J hI hF A
    A'.IsBICOn (wholeLine B S) ∧ A'.IsIIROn (wholeLine B S) := by
  classical
  let T := b4T l u hlu D hD full
  have hb (i : B) := b4MenuOpt (T.f i) (D (.inl i)) (A.utilB i) (fun t => l ≤ t) (fun t => t ∈ T.P i)
    (fun r => ((b4BuyerRound l u hlu D hD i).2 r).1) (fun _ h => Or.inr h)
    (fun t => (b4BuyerValid l u hlu D hD hJ hdom A henv hic hir i t).1)
    (fun t h => ((b4BuyerValid l u hlu D hD hJ hdom A henv hic hir i t).2 (lt_of_not_ge h)).1)
    (fun t h ha => by
      obtain ⟨_,hr,hu⟩ := (b4BuyerValid l u hlu D hD hJ hdom A henv hic hir i t).2 (lt_of_not_ge h)
      change A.utilB i t (roundMap l u D (.inl i) t) = 0
      rw [hr,hu,b4_xB_low l u hlu D hD hdom A (hpos (ha.resolve_right h)) i,mul_zero])
  have hs (j : S) := b4MenuOpt (T.g j) (D (.inr j)) (A.utilS j) (fun t => t ≤ u) (fun t => t ∈ T.Q j)
    (fun r => ((b4SellerRound l u hlu D hD j).2 r).1) (fun _ h => Or.inr h)
    (fun t => (b4SellerValid l u hlu D hD hJ hdom A henv hic hir j t).1)
    (fun t h => ((b4SellerValid l u hlu D hD hJ hdom A henv hic hir j t).2 (lt_of_not_ge h)).1)
    (fun t h ha => by
      obtain ⟨_,hr,hu⟩ := (b4SellerValid l u hlu D hD hJ hdom A henv hic hir j t).2 (lt_of_not_ge h)
      change A.utilS j t (roundMap l u D (.inr j) t) = 0
      rw [hr,hu,b4_xS_high l u hlu D hD hdom A (hpos (ha.resolve_right h)) j,mul_zero])
  change (T.lift I J hI hF A).IsBICOn _ ∧ (T.lift I J hI hF A).IsIIROn _
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i t _ r _; simpa only [T.utilB_eq hI hF A hp hact] using (hb i).1 t r
  · intro j t _ r _; simpa only [T.utilS_eq hI hF A hp hact] using (hs j).1 t r
  · intro i t _; simpa only [T.utilB_eq hI hF A hp hact] using (hb i).2 t
  · intro j t _; simpa only [T.utilS_eq hI hF A hp hact] using (hs j).2 t

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I J : Market B S}

theorem b4Interim (T : ReportTranslation B S) (hI : I.IsValid) (hF : J.family = I.family)
    (A : Mechanism J) (D : B ⊕ S → Set ℝ) (henv : A.IsNormalizedEnvelope D)
    (hmap : ∀ θ, bmMapProfile T.f T.g θ ∈ domainProfiles D) :
    (T.lift I J hI hF A).InterimIntegrable := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  constructor
  · intro i r
    let c := buyerEnvelopePay (D (.inl i)) (A.interimXB i) (T.f i r)
    let E := (fun θ : Profile B S => updateBuyer θ i r) ⁻¹' T.active
    have hm : MeasurableSet E := T.active_meas.preimage (bm_meas_updateB i r)
    apply ((integrable_const (μ := typeMeasure I) c).indicator hm).congr
    apply Filter.Eventually.of_forall
    intro θ
    change E.indicator (fun _ => c) θ = (T.lift I J hI hF A).pay (updateBuyer θ i r) (.inl i)
    by_cases ht : updateBuyer θ i r ∈ T.active
    · have hP := (henv _ (hmap (updateBuyer θ i r))).1 i
      rw [T.pay_eq hI hF A,if_pos ht,Set.indicator_of_mem (show θ ∈ E from ht),hP]
      simp [bmMapProfile,updateBuyer,c]
    · rw [T.pay_eq hI hF A,if_neg ht,Set.indicator_of_notMem (show θ ∉ E from ht)]
  · intro j r
    let c := sellerEnvelopePay (D (.inr j)) (A.interimXS j) (T.g j r)
    let E := (fun θ : Profile B S => updateSeller θ j r) ⁻¹' T.active
    have hm : MeasurableSet E := T.active_meas.preimage (bm_meas_updateS j r)
    apply ((integrable_const (μ := typeMeasure I) c).indicator hm).congr
    apply Filter.Eventually.of_forall
    intro θ
    change E.indicator (fun _ => c) θ = (T.lift I J hI hF A).pay (updateSeller θ j r) (.inr j)
    by_cases ht : updateSeller θ j r ∈ T.active
    · have hP := (henv _ (hmap (updateSeller θ j r))).2 j
      rw [T.pay_eq hI hF A,if_pos ht,Set.indicator_of_mem (show θ ∈ E from ht),hP]
      simp [bmMapProfile,updateSeller,c]
    · rw [T.pay_eq hI hF A,if_neg ht,Set.indicator_of_notMem (show θ ∉ E from ht)]

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem b4_validJ (I : Market B S) (hI : I.IsValid) (G : B ⊕ S → Measure ℝ)
    (hG : ∀ z, IsProbabilityMeasure (G z)) : (I.withLaws G).IsValid :=
  ⟨hI.family_matching,hI.family_nonempty,hI.family_downward,
   fun i => hG (.inl i),fun j => hG (.inr j)⟩

theorem b4_domainJ (I : Market B S) (hI : I.IsValid) (G : B ⊕ S → Measure ℝ)
    (hG : ∀ z, IsProbabilityMeasure (G z)) (D : B ⊕ S → Set ℝ) (hGD : ∀ z, G z (D z)ᶜ = 0) :
    ∀ᵐ θ ∂typeMeasure (I.withLaws G), θ ∈ domainProfiles D := by
  apply bmDomain_ae _ (b4_validJ I hI G hG)
  rintro (i|j)
  · exact mem_ae_iff.mpr (hGD (.inl i))
  · exact mem_ae_iff.mpr (hGD (.inr j))

end BilatMatch
end

section
open MeasureTheory Filter
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm6_mass_pos (I : Market B S) (hI : I.IsValid) (E : B ⊕ S → Set ℝ)
    (hp : ∀ z, I.law z (E z) ≠ 0) : 0 < (bm6_activeMass I E).toReal := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  unfold bm6_activeMass
  apply ENNReal.toReal_pos
  · exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hp (.inl i)))
      (Finset.prod_ne_zero_iff.mpr (fun j _ => hp (.inr j)))
  · exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _)
      (ENNReal.prod_ne_top fun j _ => measure_ne_top _ _)

theorem bm6_scale_sup (I J : Market B S) (α v p : ℝ) (hp : 0 < p)
    (h : (v : EReal) ≤ Valpha J α)
    (hmove : ∀ A : Mechanism J, A.Admissible → A.IsBICOn (wholeLine B S) → A.IsIIROn (wholeLine B S) →
      ((p*(A.GFT + α*A.Rev) : ℝ) : EReal) ≤ Valpha I α) :
    ((p*v : ℝ) : EReal) ≤ Valpha I α := by
  by_contra! hn
  obtain ⟨w,hw,hwv⟩ := EReal.exists_between_coe_real hn
  have hwv' : w/p < v := (div_lt_iff₀ hp).mpr ((mul_comm v p) ▸ (EReal.coe_lt_coe_iff.mp hwv))
  have hx : (((w/p : ℝ) : EReal)) < Valpha J α := (EReal.coe_lt_coe_iff.mpr hwv').trans_le h
  unfold Valpha ValphaOn at hx
  obtain ⟨A,hA⟩ := lt_iSup_iff.mp hx
  obtain ⟨hprop,hs⟩ := lt_iSup_iff.mp hA
  have hgt := (div_lt_iff₀ hp).mp (EReal.coe_lt_coe_iff.mp hs)
  have hbad := hmove A hprop.1 hprop.2.1 hprop.2.2
  rw [mul_comm p] at hbad
  exact (not_lt_of_ge hbad) (hw.trans (EReal.coe_lt_coe_iff.mpr hgt))

noncomputable def bm6T (B S : Type*) (n : ℕ) : ReportTranslation B S :=
  b4T (-bmLevel n) (bmLevel n) (by unfold bmLevel; linarith [Nat.cast_nonneg (α:=ℝ) n])
    (fun _ => (bmUniformGrid n : Set ℝ))
    (fun _ => Or.inl ⟨(bmUniformGrid n).finite_toSet,bm_grid_endpoints n⟩) false

theorem bm6T_active (n : ℕ) : (bm6T B S n).active = domainProfiles (bmGate B S n) := by
  ext θ
  change ((∀ i : B, false = true ∨ -bmLevel n ≤ θ.1 i) ∧ (∀ j : S, false = true ∨ θ.2 j ≤ bmLevel n)) ↔ _
  change _ ↔ ((∀ i : B, -bmLevel n ≤ θ.1 i) ∧ (∀ j : S, θ.2 j ≤ bmLevel n))
  simp

theorem bm6T_mem (n : ℕ) (θ : Profile B S) :
    bmMapProfile (bm6T B S n).f (bm6T B S n).g θ ∈ domainProfiles (fun _ => (bmUniformGrid n : Set ℝ)) := by
  have hl : -bmLevel n ≤ bmLevel n := by unfold bmLevel; linarith [Nat.cast_nonneg (α:=ℝ) n]
  let D := fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)
  have hd u : bm4Domain (-bmLevel n) (bmLevel n) (D u) := Or.inl ⟨(bmUniformGrid n).finite_toSet,bm_grid_endpoints n⟩
  exact ⟨fun i => ((b4BuyerRound _ _ hl D hd i).2 _).1, fun j => ((b4SellerRound _ _ hl D hd j).2 _).1⟩

theorem bm6T_favorable (n : ℕ) (θ : Profile B S) (hθ : θ ∈ (bm6T B S n).active) :
    (∀ i, (bm6T B S n).f i (θ.1 i) ≤ θ.1 i) ∧ (∀ j, θ.2 j ≤ (bm6T B S n).g j (θ.2 j)) := by
  have hl : -bmLevel n ≤ bmLevel n := by unfold bmLevel; linarith [Nat.cast_nonneg (α:=ℝ) n]
  let D := fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)
  have hd z : bm4Domain (-bmLevel n) (bmLevel n) (D z) := Or.inl ⟨(bmUniformGrid n).finite_toSet,bm_grid_endpoints n⟩
  rw [bm6T_active] at hθ
  constructor
  · intro i
    apply ((b4BuyerRound _ _ hl D hd i).2 _).2.trans
    exact max_le (hθ.1 i) (min_le_right _ _)
  · intro j
    apply le_trans _ ((b4SellerRound _ _ hl D hd j).2 _).2
    exact (le_min (hθ.2 j) le_rfl).trans (le_max_right _ _)

theorem bm6_cond_active (I : Market B S) (hI : I.IsValid) (n : ℕ)
    (hp : ∀ z, I.law z (bmGate B S n z) ≠ 0) :
    ∀ᵐ θ ∂typeMeasure (bm6_condMarket I (bmGate B S n)), θ ∈ (bm6T B S n).active := by
  let E := bmGate B S n
  let K := bm6_condMarket I E
  have hk := bm6_cond_valid I hI E hp
  let G (u) := ProbabilityTheory.cond (I.law u) (E u)
  have hprob : ∀ u, IsProbabilityMeasure (G u) := fun u => by cases u with
    | inl i => exact hk.buyerLaw_prob i
    | inr j => exact hk.sellerLaw_prob j
  rw [bm6T_active]
  apply b4_domainJ I hI G hprob E
  intro u
  simp [G,ProbabilityTheory.cond, Measure.smul_apply,Measure.restrict_apply (bmGate_meas n u).compl,E]

theorem bm6T_map (K : Market B S) (hK : K.IsValid) (n : ℕ) :
    MeasurePreserving (bmMapProfile (bm6T B S n).f (bm6T B S n).g)
      (typeMeasure K) (typeMeasure (K.withLaws (bmGridLaw K n))) :=
  bm_map_preserving K hK _ _ (bm6T B S n).mf (bm6T B S n).mg

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I J : Market B S}

private noncomputable def gaScore (I : Market B S) (θ : Profile B S) : ENNReal :=
  ⨆ M ∈ I.family, ∑' e : M, ENNReal.ofReal (θ.1 e.val.1 - θ.2 e.val.2)

private theorem gaEdgeMeas (A : Mechanism I) (e : B × S) :
    Measurable (fun θ : Profile B S => (θ.1 e.1 - θ.2 e.2) * A.x e θ) :=
  (((measurable_pi_apply e.1).comp measurable_fst).sub
    ((measurable_pi_apply e.2).comp measurable_snd)).mul
    (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (A.alloc_meas e)).ennreal_toReal

private theorem gaInt (A : Mechanism I)
    (h : (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * A.x e θ| ∂typeMeasure I) < ⊤) :
    Integrable A.gftIntegrand (typeMeasure I) := by
  classical
  unfold Mechanism.gftIntegrand
  simp_rw [tsum_fintype]
  apply integrable_finsetSum
  intro e _
  refine ⟨(gaEdgeMeas A e).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs] using lt_of_le_of_lt (lintegral_mono
    (fun θ => ENNReal.le_tsum (f := fun e : I.edges => ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * A.x e θ|) e)) h

private theorem gaGains (I : Market B S) (hI : I.IsValid) (hfin : FB I < ⊤)
    (M : Mechanism I) (C : ℝ) (low : ∀ θ e, (∃ ω, e ∈ M.alloc θ ω) → θ.2 e.2 - θ.1 e.1 ≤ C) :
    (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * M.x e θ| ∂typeMeasure I) < ⊤ := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  have he (θ : Profile B S) (e : I.edges) :
      ENNReal.ofReal |(θ.1 e.val.1-θ.2 e.val.2)*M.x e θ| ≤ gaScore I θ + ENNReal.ofReal C := by
    by_cases hx : ∃ ω, e.val ∈ M.alloc θ ω
    · obtain ⟨ω,hw⟩ := hx
      have hx1 : M.x e θ ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
      apply (ENNReal.ofReal_le_ofReal (show |(θ.1 e.val.1-θ.2 e.val.2)*M.x e θ| ≤ |θ.1 e.val.1-θ.2 e.val.2| by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ M.x e θ from ENNReal.toReal_nonneg)]
        exact mul_le_of_le_one_right (abs_nonneg _) hx1)).trans
      by_cases hz : 0 ≤ θ.1 e.val.1-θ.2 e.val.2
      · rw [abs_of_nonneg hz]
        apply le_trans _ (le_add_of_nonneg_right (zero_le : 0 ≤ ENNReal.ofReal C))
        apply le_trans _ (le_iSup₂_of_le (M.alloc θ ω) (M.alloc_mem θ ω) le_rfl)
        exact ENNReal.le_tsum (f := fun x : M.alloc θ ω => ENNReal.ofReal (θ.1 x.val.1 - θ.2 x.val.2)) ⟨e.val,hw⟩
      · rw [abs_of_neg (lt_of_not_ge hz),neg_sub]
        exact (ENNReal.ofReal_le_ofReal (low θ e ⟨ω,hw⟩)).trans (le_add_of_nonneg_left zero_le)
    · have hempty : {ω | e.val ∈ M.alloc θ ω} = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun ω hω => hx ⟨ω,hω⟩)
      simp [Mechanism.x,hempty]
  simp_rw [tsum_fintype]
  rw [lintegral_finsetSum]
  · apply ENNReal.sum_lt_top.mpr
    intro e _
    apply (lintegral_mono (fun θ => he θ e)).trans_lt
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    exact ENNReal.add_lt_top.mpr ⟨hfin,ENNReal.ofReal_lt_top⟩
  · intro e _; exact (gaEdgeMeas M e).abs.ennreal_ofReal

private theorem gate_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {ρ : Measure Y} {E : Set X} {φ : X → Y} {p : ENNReal}
    (hE : MeasurableSet E) (hm : μ.restrict E = p • ν) (hp : MeasurePreserving φ ν ρ)
    (f : Y → ℝ) (hf : Measurable f) :
    (∫ x, E.indicator (f ∘ φ) x ∂μ) = p.toReal * ∫ y, f y ∂ρ := by
  rw [integral_indicator hE,hm,integral_smul_measure,smul_eq_mul, ← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem bm6_gated_accounting (I J : Market B S) (hI : I.IsValid) (hfin : FB I < ⊤)
    (E : B ⊕ S → Set ℝ) (hpos : ∀ z, I.law z (E z) ≠ 0) (T : ReportTranslation B S)
    (hTE : T.active = domainProfiles E) (hF : J.family = I.family) (hE : J.edges = I.edges)
    (R : Mechanism J) (hR : R.Admissible)
    (hp : MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure (bm6_condMarket I E)) (typeMeasure J))
    (C : ℝ) (hlow : ∀ θ ∈ T.active, ∀ i j, θ.2 j - θ.1 i ≤ C)
    (hdom : ∀ θ ∈ T.active, (∀ i, T.f i (θ.1 i) ≤ θ.1 i) ∧ ∀ j, θ.2 j ≤ T.g j (θ.2 j))
    (hint : (T.lift I J hI hF R).InterimIntegrable) :
    let M := T.lift I J hI hF R
    let p := bm6_activeMass I E
    M.Admissible ∧ M.Rev = p.toReal * R.Rev ∧ p.toReal * R.GFT ≤ M.GFT := by
  classical
  let M := T.lift I J hI hF R
  let p := bm6_activeMass I E
  let φ := bmMapProfile T.f T.g
  have hμ : (typeMeasure I).restrict T.active = p • typeMeasure (bm6_condMarket I E) := hTE ▸ bm6_cond_profile I hI E hpos
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  have hpt : p ≠ ⊤ := by
    apply ENNReal.mul_ne_top <;> apply ENNReal.prod_ne_top <;> intro _ _ <;> exact measure_ne_top _ _
  have hmg : (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.1.1-θ.2 e.1.2)*M.x e θ| ∂typeMeasure I) < ⊤ := by
    apply gaGains I hI hfin M C
    rintro θ e ⟨ω,hω⟩
    by_cases ht : θ ∈ T.active
    · exact hlow θ ht _ _
    · simp [M,ReportTranslation.lift,ht] at hω
  let payabs (θ : Profile B S) := ∑' z, ENNReal.ofReal |R.pay θ z|
  have hpa (θ : Profile B S) : (∑' z, ENNReal.ofReal |M.pay θ z|) = T.active.indicator (payabs ∘ φ) θ := by
    by_cases ht : θ ∈ T.active <;> simp [M,ReportTranslation.pay_eq,ht,payabs,φ]
  have habs : (∫⁻ θ, ∑' z, ENNReal.ofReal |M.pay θ z| ∂typeMeasure I) < ⊤ := by
    simp_rw [hpa]
    rw [lintegral_indicator T.active_meas _,hμ,lintegral_smul_measure,smul_eq_mul]
    have mp : Measurable payabs := Measurable.tsum fun z => (R.pay_meas z).abs.ennreal_ofReal
    rw [show (∫⁻ θ, (payabs ∘ φ) θ ∂typeMeasure (bm6_condMarket I E)) = _ from hp.lintegral_comp mp]
    exact ENNReal.mul_lt_top hpt.lt_top hR.1
  refine ⟨⟨habs,hmg,hint⟩,?_,?_⟩
  · let rev (θ : Profile B S) := ∑' z, R.pay θ z
    unfold Mechanism.Rev
    calc
      _ = ∫ θ, T.active.indicator (rev ∘ φ) θ ∂typeMeasure I := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro θ
        by_cases ht : θ ∈ T.active <;> simp [ReportTranslation.pay_eq,ht,rev,φ]
      _ = _ := gate_integral T.active_meas hμ hp rev (Measurable.tsum R.pay_meas)
  · have mr : Measurable R.gftIntegrand := Measurable.tsum (fun e : J.edges => gaEdgeMeas R e)
    have hir := gaInt R hR.2.1
    have hi : Integrable (T.active.indicator (R.gftIntegrand ∘ φ)) (typeMeasure I) := by
      apply (integrable_indicator_iff T.active_meas).mpr
      change Integrable _ ((typeMeasure I).restrict _)
      rw [hμ]
      exact ((hp.integrable_comp hir.aestronglyMeasurable).mpr hir).smul_measure hpt
    change p.toReal * (∫ θ, R.gftIntegrand θ ∂typeMeasure J) ≤ ∫ θ, M.gftIntegrand θ ∂typeMeasure I
    rw [← gate_integral T.active_meas hμ hp R.gftIntegrand mr]
    apply integral_mono hi (gaInt M hmg)
    intro θ
    by_cases ht : θ ∈ T.active
    · rw [indicator_of_mem ht]
      change R.gftIntegrand (φ θ) ≤ M.gftIntegrand θ
      unfold Mechanism.gftIntegrand
      rw [hE]; simp only [tsum_fintype]
      apply Finset.sum_le_sum
      intro e _
      rw [show M.x e.val θ = R.x e.val (φ θ) from (T.x_eq hI hF R θ e.val).trans (if_pos ht)]
      exact mul_le_mul_of_nonneg_right (sub_le_sub ((hdom θ ht).1 _) ((hdom θ ht).2 _)) ENNReal.toReal_nonneg
    · rw [indicator_of_notMem ht]
      simp [M,Mechanism.gftIntegrand,T.x_eq,ht]

end BilatMatch
end

section
open MeasureTheory Filter
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]
theorem bm6_one_gate (I : Market B S) (hI : I.IsValid) (hfin : FB I < ⊤)
    (α : ℝ) (hα : 0 ≤ α) (n : ℕ) (hp : ∀ z, I.law z (bmGate B S n z) ≠ 0) (v : ℝ) :
    let E := bmGate B S n
    let K := bm6_condMarket I E
    let J := K.withLaws (bmGridLaw K n)
    (v : EReal) ≤ Valpha J α → (((bm6_activeMass I E).toReal * v : ℝ) : EReal) ≤ Valpha I α := by
  classical
  let E := bmGate B S n
  let K := bm6_condMarket I E
  let G := bmGridLaw K n
  let J := K.withLaws G
  let T := bm6T B S n
  let D := fun _ : B ⊕ S => (bmUniformGrid n : Set ℝ)
  let p := (bm6_activeMass I E).toReal
  have hK := bm6_cond_valid I hI E hp
  have hG := bmGridLaw_finite K hK n
  have hJ := b4_validJ K hK G (fun u => (hG u).1)
  have hdom := b4_domainJ K hK G (fun u => (hG u).1) D (fun u => (hG u).2)
  have hmap := bm6T_map K hK n
  have hl : -bmLevel n ≤ bmLevel n := by unfold bmLevel; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hd (u : B ⊕ S) : bm4Domain (-bmLevel n) (bmLevel n) (D u) :=
    Or.inl ⟨(bmUniformGrid n).finite_toSet,bm_grid_endpoints n⟩
  change (v : EReal) ≤ Valpha J α → ((p*v : ℝ) : EReal) ≤ Valpha I α
  intro hval
  apply bm6_scale_sup I J α v p (bm6_mass_pos I hI E hp) hval
  intro A had hbic hir
  let R := bm6_reprice A D (fun _ => (bmUniformGrid n).finite_toSet)
  obtain ⟨hr,hmB,hmS,henv,hgain,hrev⟩ := bm6_reprice_properties J hJ D
    (fun _ => (bmUniformGrid n).finite_toSet) hdom A had hbic hir
  have hr' := bm_normalized_ic_ir hJ (-bmLevel n) (bmLevel n) hl D
    (fun _ => Or.inl (bmUniformGrid n).finite_toSet) hdom R henv hmB hmS
  have hk' := b4LiftIC (-bmLevel n) (bmLevel n) hl D hd false hK hJ rfl R henv hdom hr'.1 hr'.2
    (by simp) hmap (bm6_cond_active I hI n hp)
  have hi' := bm6_gate_ic I hI E hp T (bm6T_active n) J rfl R hk'.1 hk'.2
  have hh : ∀ θ ∈ T.active, ∀ i j, θ.2 j - θ.1 i ≤ bmLevel n - (-bmLevel n) := by
    intro θ hθ i j
    rw [bm6T_active] at hθ
    exact sub_le_sub (hθ.2 j) (hθ.1 i)
  have hint := b4Interim T hI (show J.family = I.family from rfl) R D henv (bm6T_mem n)
  obtain ⟨had',hR',hG'⟩ := bm6_gated_accounting I J hI hfin E hp T (bm6T_active n)
    rfl rfl R hr hmap _ hh (bm6T_favorable n) hint
  let M := T.lift I J hI rfl R
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hobj : p*(A.GFT+α*A.Rev) ≤ M.GFT+α*M.Rev := by
    change M.Rev = p*R.Rev at hR'
    change p*R.GFT ≤ M.GFT at hG'
    change A.GFT = R.GFT at hgain
    change A.Rev ≤ R.Rev at hrev
    rw [hR',hgain,mul_add]
    exact add_le_add hG' (by calc p * (α * A.Rev) ≤ p * (α * R.Rev) := by gcongr
                                _ = α * (p * R.Rev) := by ring)
  unfold Valpha ValphaOn
  exact le_iSup_of_le M (le_iSup_of_le (And.intro had' (And.intro hi'.1 hi'.2)) (EReal.coe_le_coe_iff.mpr hobj))
end BilatMatch
open BilatMatch
theorem solution (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (hfin : FB I < ⊤)
    (hdiscrete :
      ∀ (GB : B → Measure ℝ) (GS : S → Measure ℝ),
        (∀ i, IsFiniteSupport (GB i)) → (∀ j, IsFiniteSupport (GS j)) →
          let J : Market B S := { I with buyerLaw := GB, sellerLaw := GS }
          FB J < ⊤ → ((β * (FB J).toReal : ℝ) : EReal) ≤ Valpha J α) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ Valpha I α := by
  classical
  let E := bmGate B S
  let K := fun n => bm6_condMarket I (E n)
  let J := fun n => (K n).withLaws (bmGridLaw (K n) n)
  obtain ⟨hevent,hlim⟩ := bmGate_grid_converges I hI hfin
  apply le_of_tendsto (EReal.tendsto_coe.mpr (tendsto_const_nhds.mul hlim))
  filter_upwards [hevent] with n hn
  obtain ⟨hp,hf⟩ := hn
  have hk := bm6_cond_valid I hI (E n) hp
  have hs u : IsFiniteSupport (bmGridLaw (K n) n u) :=
    ⟨(bmGridLaw_finite (K n) hk n u).1, bmUniformGrid n,(bmGridLaw_finite (K n) hk n u).2⟩
  have hv : (((β * (FB (J n)).toReal) : ℝ) : EReal) ≤ Valpha (J n) α :=
    hdiscrete (fun i => bmGridLaw (K n) n (.inl i)) (fun j => bmGridLaw (K n) n (.inr j))
      (fun i => hs (.inl i)) (fun j => hs (.inr j)) hf
  have ht := bm6_one_gate I hI hfin α hα n hp (β*(FB (J n)).toReal) hv
  change ((β * ((bm6_activeMass I (E n)).toReal * (FB (J n)).toReal) : ℝ) : EReal) ≤ _
  rw [mul_left_comm β]
  exact ht
end
