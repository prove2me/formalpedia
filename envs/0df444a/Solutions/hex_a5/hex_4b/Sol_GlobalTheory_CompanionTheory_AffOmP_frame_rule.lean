-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AffOmP.frame_rule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:15:52.882882+00:00
-- url     : https://prove2.me/submissions/6c8d0278-d71a-4a32-8450-8fe5660737d1

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_e5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormFrame
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_2a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVanishOfFrame
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Definitions.hex_3a.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialTransfer
import Definitions.hex_35.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFormsOfFormUniqueness
import Theorems.hex_69.hex_24.Thm_GlobalTheory_CompanionTheory_AffOmP_ring_diff
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_CompanionTheory_AffOmP_prod_sub_fil
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_20.hex_1f.Thm_P2M_FubiniStudyChowHeightFormula__Adr_IsExp_mul_40f3e60cbb53
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AffOmP
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ}
namespace GlobalTheory.CompanionTheory.AffOmP
theorem _root_.solution (hF : IsFil Φ Fil) (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T) (hc : E.GrConst Fil)
    {A : Type} [CommRing A] [Algebra R A] (θ : A →ₐ[R] Φ.A.obj E.D) (τ : Fin d → A) (ht : E.Coords fun i => θ (τ i))
    {a : ℕ} (g₀ : A) (g : Fin a → A) (p : Fin a → Fin d → A)
    (hp : ∀ k, KaehlerDifferential.D R A (g k) = ∑ i, p k i • KaehlerDifferential.D R A (τ i))
    (s : ComposableArrows C a) :
    liftF E σ θ g₀ g s - ∑ I : Fin a → Fin d, E.form σ I (θ (g₀ * ∏ k, p k (I k))) s ∈ (Fil ((a : ℤ) + 1)).S _ := by
  classical
  let T := s.obj (Fin.last a)
  have hx0 : ∀ x : Φ.A.obj E.D, x ∈ (Fil ((0 : ℕ) : ℤ)).S E.D := fun x => by
    rw [hF.top _ (by simp)]
    trivial
  have hcong : ∀ (m m' : E.D ⟶ T) (x : Φ.A.obj E.D), (Φ.A.map m').hom x - (Φ.A.map m).hom x ∈ (Fil ((1 : ℕ) : ℤ)).S T := by
    intro m m' x
    have := hc 0 m' m (hx0 x)
    simpa using this
  let mS : Fin a → (E.D ⟶ T) := fun k => σ _ ≫ s.map (homOfLE (Fin.le_last k.succ))
  let mC : Fin a → (E.D ⟶ T) := fun k => σ _ ≫ s.map (homOfLE (Fin.le_last k.castSucc))
  let fS : Fin a → (A →ₐ[R] Φ.A.obj T) := fun k => (Φ.A.map (mS k)).hom.comp θ
  let fC : Fin a → (A →ₐ[R] Φ.A.obj T) := fun k => (Φ.A.map (mC k)).hom.comp θ
  let F : A →ₐ[R] Φ.A.obj T := (Φ.A.map (σ T)).hom.comp θ
  let w : Fin a → Fin d → Φ.A.obj T := fun k i => fS k (τ i) - fC k (τ i)
  have hw : ∀ k i, (Φ.A.map (s.map (homOfLE (Fin.le_last k.succ)))).hom
      (E.a σ i (s.map (homOfLE (Fin.castSucc_lt_succ (i := k)).le))) = w k i := by
    intro k i
    have e : (σ _ ≫ s.map (homOfLE (Fin.castSucc_lt_succ (i := k)).le)) ≫ s.map (homOfLE (Fin.le_last k.succ)) = mC k := by
      rw [Category.assoc, ← s.map_comp]
      rfl
    rw [Frame.a, ← E.nat, e, ht]
    rfl
  have hform : ∀ (I : Fin a → Fin d) (x : A), E.form σ I (θ x) s = (∏ k, w k (I k)) * F x := by
    intro I x
    unfold Frame.form
    refine congrArg (· * _) (Finset.prod_congr rfl fun k _ => hw k (I k))
  have hlift : liftF E σ θ g₀ g s = F g₀ * ∏ k, (fS k (g k) - fC k (g k)) := by
    unfold liftF
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun k _ => ?_)
    have e1 : (Φ.A.map (mS k)).hom (θ (g k)) = (Φ.A.map (s.map (homOfLE (Fin.le_last k.succ)))).hom ((Φ.A.map (σ _)).hom (θ (g k))) := by
      simp only [mS, Functor.map_comp]
      rfl
    have e2 : (Φ.A.map (mC k)).hom (θ (g k)) = (Φ.A.map (s.map (homOfLE (Fin.le_last k.castSucc)))).hom ((Φ.A.map (σ _)).hom (θ (g k))) := by
      simp only [mC, Functor.map_comp]
      rfl
    change _ = (Φ.A.map (mS k)).hom (θ (g k)) - (Φ.A.map (mC k)).hom (θ (g k))
    rw [e1, e2]
  have hFS : ∀ k x, fS k x - fC k x ∈ (Fil ((1 : ℕ) : ℤ)).S T := fun k x => hcong _ _ _
  have hwJ : ∀ k i, w k i ∈ (Fil ((1 : ℕ) : ℤ)).S T := fun k i => hFS k _
  have hJ2 : (Fil ((1 : ℕ) : ℤ)).S T * (Fil ((1 : ℕ) : ℤ)).S T ≤ (Fil ((2 : ℕ) : ℤ)).S T := by
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    exact hF.mul 1 1 T hx hy
  let v : Fin a → Φ.A.obj T := fun k => ∑ i, F (p k i) * w k i
  have hv1 : ∀ k, v k ∈ (Fil ((1 : ℕ) : ℤ)).S T := fun k =>
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hwJ k i)
  have hdiff : ∀ k, (fS k (g k) - fC k (g k)) - v k ∈ (Fil ((2 : ℕ) : ℤ)).S T := by
    intro k
    have h1 := ring_diff _ _ hJ2 (fC k) (fS k) (hFS k) τ (g k) (p k) (hp k)
    have h2 : ∑ i, fC k (p k i) * (fS k (τ i) - fC k (τ i)) - v k ∈ (Fil ((2 : ℕ) : ℤ)).S T := by
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [← sub_mul]
      exact hF.mul 1 1 T (hcong _ _ _) (hwJ k i)
    have := add_mem h1 h2
    simpa using this
  have hprod := prod_sub_fil hF T Finset.univ (fun k => fS k (g k) - fC k (g k)) v
    (fun k _ => hFS k _) (fun k _ => hv1 k) (fun k _ => hdiff k)
  have hsum : ∑ I : Fin a → Fin d, E.form σ I (θ (g₀ * ∏ k, p k (I k))) s = F g₀ * ∏ k, v k := by
    have e : ∏ k, v k = ∑ I : Fin a → Fin d, ∏ k, F (p k (I k)) * w k (I k) := by
      simp only [v]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hform, map_mul, map_prod, Finset.prod_mul_distrib]
    ring
  rw [hlift, hsum, ← mul_sub]
  have hc' : ((Finset.univ : Finset (Fin a)).card + 1 : ℕ) = a + 1 := by simp
  rw [hc'] at hprod
  have := Ideal.mul_mem_left _ (F g₀) hprod
  simpa using this
end GlobalTheory.CompanionTheory.AffOmP
