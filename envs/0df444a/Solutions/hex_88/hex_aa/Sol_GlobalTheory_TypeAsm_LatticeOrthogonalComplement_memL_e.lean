-- Prove2me | solution 1 for GlobalTheory.TypeAsm.LatticeOrthogonalComplement.memL_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:51:12.773765+00:00
-- url     : https://prove2.me/submissions/dcc56de6-84ed-4ed8-87d0-13938df12cbc

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFrameSelfNormalFormExistsProofStatement
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_f3.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefinitePartLatticeDiscriminantEqQuotien
import Definitions.hex_15.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddedDatumOfTermDefiniteSpace
import Definitions.hex_8f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BaseLatticeConstructionHolds
import Theorems.hex_47.hex_14.Thm_GlobalTheory_TypeAsm_LatticeOrthogonalComplement_mem_perp_lattice_flag_iff
import Theorems.hex_88.hex_57.Thm_GlobalTheory_TypeAsm_LatticeOrthogonalComplement_e_wSp
import Theorems.hex_16.hex_4b.Thm_GlobalTheory_ModIdent_mem_perp_lattice_flag_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.LatticeOrthogonalComplement
variable {K V W : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
  [IsScalarTower (𝓞 K) K W] {H : HermSpace K V} {HW : HermSpace K W} {r : ℕ}
variable {F : FlagD H r} {e : W →ₗ[K] V}
namespace GlobalTheory.TypeAsm.LatticeOrthogonalComplement
theorem _root_.solution (hE : IsEmb F HW e) (Λ : Submodule (𝓞 K) V) (w : W) :
    e w ∈ flagPairDefinitePartLattice F F Λ ↔ w ∈ lat0 F e Λ :=
  (mem_perp_lattice_flag_iff F Λ _).trans ⟨fun h => h.1, fun h => ⟨h, e_wSp hE w⟩⟩
end GlobalTheory.TypeAsm.LatticeOrthogonalComplement
