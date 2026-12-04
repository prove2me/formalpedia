-- Prove2me | solution 1 for UpperTheory.V.Loc.PstExact.dmap_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:23:28.694147+00:00
-- url     : https://prove2.me/submissions/9bc464d0-8237-4d13-9290-49b796ad76c5

import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimension
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_30.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PstExact
import Theorems.hex_93.hex_24.Thm_GlobalTheory_Pst_DmapNonzero_tensV_eq_rTensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne TensorProduct Module GlobalTheory.Pst.DpstMap GlobalTheory.Pst.DmapNonzero
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PstExact
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K LL : FinExt l}
  {V₀ V₁ V₂ : Type} [AddCommGroup V₀] [Module ↥LL.1 V₀] [Module ℚ_[l] V₀] [IsScalarTower ℚ_[l] ↥LL.1 V₀]
  [AddCommGroup V₁] [Module ↥LL.1 V₁] [Module ℚ_[l] V₁] [IsScalarTower ℚ_[l] ↥LL.1 V₁]
  [AddCommGroup V₂] [Module ↥LL.1 V₂] [Module ℚ_[l] V₂] [IsScalarTower ℚ_[l] ↥LL.1 V₂]
  {ρ₀ : Representation ↥LL.1 ↥(GK K) V₀} {ρ₁ : Representation ↥LL.1 ↥(GK K) V₁}
  {ρ₂ : Representation ↥LL.1 ↥(GK K) V₂}
variable {i : V₀ →ₗ[↥LL.1] V₁} {p : V₁ →ₗ[↥LL.1] V₂} (hi : ∀ g v, i (ρ₀ g v) = ρ₁ g (i v))
  (hp : ∀ g v, p (ρ₁ g v) = ρ₂ g (p v))
namespace UpperTheory.V.Loc.PstExact
theorem _root_.solution (h1 : Function.Injective i) (h2 : Function.Exact i p) :
    Function.Injective (dmap P hi) ∧ Function.Exact (dmap P hi) (dmap P hp) := by
  have hex : Function.Exact (i.restrictScalars ℚ_[l]) (p.restrictScalars ℚ_[l]) := h2
  have hexT := Module.Flat.rTensor_exact (Bst P) hex
  have hinj : Function.Injective ((i.restrictScalars ℚ_[l]).rTensor (Bst P)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ h1
  refine ⟨fun x y h => Subtype.ext (hinj ?_), fun y => ⟨fun h => ?_, ?_⟩⟩
  · rw [← tensV_eq_rTensor, ← tensV_eq_rTensor]; exact congrArg Subtype.val h
  · have h0 : tensV P p (y : V₁ ⊗[ℚ_[l]] Bst P) = 0 := congrArg Subtype.val h
    rw [tensV_eq_rTensor] at h0
    obtain ⟨z, hz⟩ := (hexT _).mp h0
    have hz' : tensV P i z = y := by rw [tensV_eq_rTensor]; exact hz
    obtain ⟨K', hK'⟩ := (mem_Dpst P ρ₁).mp y.2
    have hzD : z ∈ Dpst P ρ₀ := by
      refine (mem_Dpst P ρ₀).mpr ⟨K', fun g hg => hinj ?_⟩
      rw [← tensV_eq_rTensor, ← tensV_eq_rTensor, tensV_stRep P ρ₀ ρ₁ i hi, hz', hK' g hg]
    exact ⟨⟨z, hzD⟩, Subtype.ext hz'⟩
  · rintro ⟨x, rfl⟩
    refine Subtype.ext ?_
    change tensV P p (tensV P i x) = 0
    rw [tensV_eq_rTensor, tensV_eq_rTensor]
    exact (hexT _).2 ⟨_, rfl⟩
end UpperTheory.V.Loc.PstExact
