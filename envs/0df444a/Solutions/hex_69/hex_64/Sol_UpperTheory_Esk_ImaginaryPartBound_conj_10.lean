-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.conj_10
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:44:30.966261+00:00
-- url     : https://prove2.me/submissions/394087c4-ac72-4ae5-a889-d29e5359481c

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
import Theorems.hex_a3.hex_55.Thm_UpperTheory_Esk_ImaginaryPartBound_no_eig
import Theorems.hex_e4.hex_46.Thm_UpperTheory_Esk_ImaginaryPartBound_fix_of_10
import Theorems.hex_f7.hex_a8.Thm_UpperTheory_Esk_ImaginaryPartBound_vecMul_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.ImaginaryPartBound
theorem _root_.solution (hE : E0d) (hD : D.Ax) (γ : PG F) (hell : D.TotEll γ.out) (δ : GL (Fin 2) F) :
    ((δ : PG F) * γ * (δ : PG F)⁻¹).out 1 0 ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := hE F I Gf D hD
  have : Nontrivial I := hD.two
  obtain ⟨v⟩ : Nonempty I := inferInstance
  intro h0
  have hγ : ((γ.out : GL (Fin 2) F) : PG F) = γ := by
    exact QuotientGroup.out_eq' γ
  have hfix : Fix ![0, 1] ((δ : PG F) * ((γ.out : GL (Fin 2) F) : PG F) * (δ : PG F)⁻¹) := by
    rw [hγ]
    exact ⟨_, fix_of_10 _ h0⟩
  obtain ⟨c', hc'⟩ := (h11 _ γ.out δ).mp hfix
  exact no_eig D.σ v γ.out (hell v) _ (vecMul_ne δ) c' hc'
end UpperTheory.Esk.ImaginaryPartBound
