-- Prove2me | solution 1 for GlobalTheory.T.exists_definiteUnitary_function_polynomial_mul_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:04:45.208547+00:00
-- url     : https://prove2.me/submissions/2df4e32f-dbf4-4c5d-a7dc-ff5828d4b1ff

import Mathlib
import Definitions.hex_14.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDefiniteUnitaryFunctionPolynomialMulSmooth
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDefiniteUnitaryFunctionPolynomialMulSmoothStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_d2.hex_77.Thm_GlobalTheory_UnitaryBC_exists_fun_of_poly_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (m : ℕ) (p : Fin m → infU E n → ℂ) (e : Fin m → finU E n → ℂ), (∀ i, p i ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j}) → (∀ i, ∃ V : Subgroup (finU E n), IsOpen (V : Set (finU E n)) ∧ ∀ u ∈ V, ∀ g, e i (g * u) = e i g) → ∃ φ : UA E n → ℂ, Continuous φ ∧ IsOpen {k : finU E n | RU E n k φ = φ} ∧ FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : infU E n => RU E n k φ)) ∧ ∀ (g : finU E n) (k : infU E n), φ (g.1 * k.1) = ∑ i, p i k * e i g := by
  first | exact @GlobalTheory.UnitaryBC.exists_fun_of_poly_smooth | exact GlobalTheory.UnitaryBC.exists_fun_of_poly_smooth | (intros; apply GlobalTheory.UnitaryBC.exists_fun_of_poly_smooth <;> assumption)
end _root_.GlobalTheory.T
