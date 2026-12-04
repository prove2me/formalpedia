-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.PtExist.inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:50:15.448566+00:00
-- url     : https://prove2.me/submissions/d9b95c7e-a028-4929-90d9-d00a3670e5cd

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_6b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDual
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Theorems.hex_cf.hex_e0.Thm_GlobalTheory_Mem_Col2_PtExist_mem_uad_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.PtExist
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "ι" => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)
variable [StarRing E] (hc : CMData F E)
local notation "σ" => Formalism.UG.sigR (CMData.sig hc) (FiniteAdeleRing (𝓞 F) F)
variable (Q : Finset (HeightOneSpectrum (𝓞 E)))
variable {hc Q} {n : ℕ}
namespace GlobalTheory.Mem.Col2.PtExist
theorem _root_.solution {g : GL (Fin n) (AfE F E)} (hg : g ∈ UAd hc n) (i j : Fin n) :
    ((g⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) i j =
      σ ((g : Matrix (Fin n) (Fin n) (AfE F E)) j i) := by
  rw [Units.inv_eq_of_mul_eq_one_left ((mem_uad_iff g).1 hg)]
  rfl
end GlobalTheory.Mem.Col2.PtExist
