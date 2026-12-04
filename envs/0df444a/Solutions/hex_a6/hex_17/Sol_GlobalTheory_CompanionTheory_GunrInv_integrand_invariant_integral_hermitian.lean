-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GunrInv.integrand_invariant_integral_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:19:09.939593+00:00
-- url     : https://prove2.me/submissions/a249ea7c-bf2b-463f-84fd-953737022dc5

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_2d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralHermitianInvariance
import Theorems.hex_d4.hex_39.Thm_GlobalTheory_CompanionTheory_GunrInv_multiplicity_add_lattice_preserving
import Theorems.hex_36.hex_91.Thm_GlobalTheory_CompanionTheory_GunrInv_jtR_add
import Theorems.hex_50.hex_4d.Thm_GlobalTheory_CompanionTheory_GunrInv_character_add_integral_hermitian
import Theorems.hex_43.hex_78.Thm_GlobalTheory_CompanionTheory_GunrInv_mulVec_mem_L
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrInv
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen
  PositivityTheory.SiegelWeilFormula.Gunr Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.GunrInv
theorem _root_.solution : HermitianLatticeInvariance := by
  intro F E _ _ _ _ _ σ M n d J T bs v ψv S σS ϖ ε hG hT μv lam L hL z b h hh
  unfold whI
  rw [jtR_add hG μv b h hh, character_add_integral_hermitian hG hT b h hh]
  have e : nu2 lam L L (b + h).1 = nu2 lam L L b.1 := by
    rw [AddSubgroup.coe_add]
    exact multiplicity_add_lattice_preserving lam L _ _ (mulVec_mem_L hG L hL _ hh)
  rw [e]
end GlobalTheory.CompanionTheory.GunrInv
