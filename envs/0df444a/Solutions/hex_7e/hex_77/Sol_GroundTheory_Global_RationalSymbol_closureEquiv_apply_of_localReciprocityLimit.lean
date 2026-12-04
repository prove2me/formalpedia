-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.closureEquiv_apply_of_localReciprocityLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:15:05.650168+00:00
-- url     : https://prove2.me/submissions/f987ee39-5e2e-4544-9a3c-390d80f3b685

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Theorems.hex_37.hex_a6.Thm_GroundTheory_Global_RationalSymbol_continuous_padicRingEquiv
import Theorems.hex_2f.hex_5c.Thm_GroundTheory_Global_RationalSymbol_continuous_padicRingEquiv_symm
import Theorems.hex_52.hex_b3.Thm_GroundTheory_Global_RationalSymbol_closureEquiv_algebraMap
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_51.hex_bf.Thm_GroundTheory_LocalField_localArtinMap_apply
import Theorems.hex_74.hex_12.Thm_GroundTheory_LocalField_topologicalAbelianizationEquiv_mk_apply
import Theorems.hex_c7.hex_72.Thm_GroundTheory_LocalField_transport_localArtinMap_apply_of_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
open GroundTheory.Global.RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ))
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution (x : (v.adicCompletion ℚ)ˣ)
    {τ : AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ]
      AlgebraicClosure (v.adicCompletion ℚ)}
    (hτ : (τ : TopologicalAbelianization (AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ]
      AlgebraicClosure (v.adicCompletion ℚ))) =
        LocalField.localReciprocityLimit (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)) x)
    {τ' : AlgebraicClosure ℚ_[prime v] ≃ₐ[ℚ_[prime v]] AlgebraicClosure ℚ_[prime v]}
    (hτ' : (τ' : TopologicalAbelianization (AlgebraicClosure ℚ_[prime v] ≃ₐ[ℚ_[prime v]]
      AlgebraicClosure ℚ_[prime v])) =
        LocalField.localReciprocityLimit ℚ_[prime v] (AlgebraicClosure ℚ_[prime v])
          (Units.map (padicRingEquiv v).toRingHom.toMonoidHom x))
    {y : AlgebraicClosure (v.adicCompletion ℚ)}
    (hy : y ∈ LocalField.maximalAbelianExtension (v.adicCompletion ℚ)
      (AlgebraicClosure (v.adicCompletion ℚ))) :
    closureEquiv v (τ y) = τ' (closureEquiv v y) := by
  have h := LocalField.transport_localArtinMap_apply_of_continuous (padicRingEquiv v)
    (continuous_padicRingEquiv v) (continuous_padicRingEquiv_symm v) (closureEquiv v)
    (closureEquiv_algebraMap v) x hy
  rw [LocalField.localArtinMap_apply, LocalField.localArtinMap_apply, ← hτ, ← hτ',
    LocalField.topologicalAbelianizationEquiv_mk_apply,
    LocalField.topologicalAbelianizationEquiv_mk_apply] at h
  exact h
end GroundTheory.Global.RationalSymbol
