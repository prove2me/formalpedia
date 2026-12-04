-- Prove2me | solution 1 for GlobalTheory.Mem.Dil.mem_of_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:02:15.587096+00:00
-- url     : https://prove2.me/submissions/9e16650a-1e00-4c2b-8e65-400c3c76c4bb

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_32.hex_dd.Thm_GlobalTheory_LocDict_exists_inv
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_55.hex_30.Thm_GlobalTheory_ThetaAct_exists_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Dil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {hc : Formalism.BasicNotions.CMData F E} {n T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {S : Formalism.L2.Forms.StepLevel F E hc.sig (1 : Matrix (Fin n) (Fin n) E) T f bad}
  {π : 𝓞 E} {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)}
local notation "ι" => Formalism.UG.inclE (F := F) (v.adicCompletion F)
namespace GlobalTheory.Mem.Dil
theorem _root_.solution {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (κ : 𝓞 E →+* A) {m : M} (hm : m ≠ 0)
    (hP : ∀ i ∈ P.asIdeal, κ i • m = 0) {d : 𝓞 E} (hd : κ d • m = 0) : d ∈ P.asIdeal := by
  by_contra hdn
  obtain ⟨y, i, hi, hyi⟩ := P.isMaximal.exists_inv hdn
  apply hm
  have e : κ (y * d + i) • m = m := by rw [hyi, map_one, one_smul]
  rw [← e, map_add, add_smul, map_mul, mul_smul, hd, smul_zero, hP i hi, zero_add]
end GlobalTheory.Mem.Dil
