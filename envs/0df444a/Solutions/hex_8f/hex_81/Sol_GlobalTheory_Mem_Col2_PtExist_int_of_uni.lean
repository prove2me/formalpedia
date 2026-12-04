-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.PtExist.int_of_uni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:24:39.618848+00:00
-- url     : https://prove2.me/submissions/ef9eb884-dab2-4da0-bfa5-9e6f534c1ce3

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_6b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDual
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Theorems.hex_bb.hex_fe.Thm_GlobalTheory_Mem_Col2_PtExist_inv_apply
import Theorems.hex_a5.hex_bc.Thm_GlobalTheory_Mem_Col2_adAt_apply
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff
import Theorems.hex_e2.hex_16.Thm_GlobalTheory_Mem_Col2_valued_sigR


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
theorem _root_.solution (hQ : ∀ P ∈ Q, conjPrime₂ P ∉ Q) {k : GL (Fin n) (AfE F E)} (hk : k ∈ UAd hc n)
    (h1 : ∀ w, conjPrime₂ w ∉ Q → ∀ i j, Valued.v (adAt F w ((k : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ≤ 1)
    (h2 : ∀ w, conjPrime₂ w ∉ Q → ∀ i j,
      Valued.v (adAt F w (((k⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ≤ 1) (i j : Fin n) :
    (k : Matrix (Fin n) (Fin n) (AfE F E)) i j ∈ RInt F E := by
  refine (mem_rInt_iff F E _).2 fun w => ?_
  by_cases h : conjPrime₂ w ∈ Q
  · have e := inv_apply (inv_mem hk) i j
    rw [inv_inv] at e
    rw [← adAt_apply, e, valued_sigR]
    exact h2 _ (hQ _ h) j i
  · exact h1 w h i j
end GlobalTheory.Mem.Col2.PtExist
