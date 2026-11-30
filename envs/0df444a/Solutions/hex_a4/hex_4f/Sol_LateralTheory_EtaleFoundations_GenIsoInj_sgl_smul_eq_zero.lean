-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.GenIsoInj.sgl_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:07.773134+00:00
-- url     : https://prove2.me/submissions/59e78be6-f620-4fa5-a94d-d7a0cdcb5805

import Definitions.hex_1c.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorMapIsIsoOfInjSurj
import Definitions.hex_e2.hex_31.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsLocallyGenerated
import Definitions.hex_e3.hex_72.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosure
import Definitions.hex_50.hex_04.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsSeparatedAndGlue
import Definitions.hex_49.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_ZModInj
import Definitions.hex_ba.hex_9f.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorMapInjectiveOfSectionsGlu
import Theorems.hex_2b.hex_91.Thm_LateralTheory_EtaleFoundations_TwMulPf_sec_map_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.GenIsoInj
namespace LateralTheory.EtaleFoundations.GenIsoInj
theorem _root_.solution {q : ℕ} {F : Shv (ZMod q)} {U : Scheme.{0}} (c : ℕ) (x : Sec F U)
    (h : c • Sec.map (sglι F) x = 0) : c • x = 0 := by
  let ψ : (sgl F).X 0 ⟶ F := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F).hom
  have hψ : sglι F ≫ ψ = 𝟙 F := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F).inv_hom_id
  have e : ∀ y : Sec F U, Sec.map ψ (Sec.map (sglι F) y) = y := fun y => by
    rw [TwMulPf.sec_map_comp, hψ, TwMulPf.sec_map_id]
  have h' : Sec.map (sglι F) (c • x) = Sec.map (sglι F) 0 := by
    rw [show Sec.map (sglι F) (c • x) = c • Sec.map (sglι F) x from map_nsmul _ c x, h]
    exact (map_zero _).symm
  have := congrArg (Sec.map ψ) h'
  rwa [e, e] at this
end LateralTheory.EtaleFoundations.GenIsoInj
