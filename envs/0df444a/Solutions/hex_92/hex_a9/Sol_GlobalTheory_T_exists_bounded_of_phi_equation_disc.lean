-- Prove2me | solution 1 for GlobalTheory.T.exists_bounded_of_phi_equation_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:49.386373+00:00
-- url     : https://prove2.me/submissions/a281d078-ccc3-4f34-b6a7-28655e0110ff

import Mathlib
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedOfPhiEquationDisc
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c3.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedOfPhiEquationDiscStatement
import Theorems.hex_b1.hex_00.Thm_GlobalTheory_BSP_exists_bounded_of_phi_equation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (A : Type) [CommRing A] (s : bk.S →+* A) (ι : Type), TopBasis s bk.J ι → ∀ (φ : A →+* A), φ (s X) = s X ^ l → ∀ (Φ : Disc l (s X) bk.ρ₀ →+* Disc l (s X) bk.ρ₀), IsDiscMap φ Φ → ∀ (κ : Type) (c : κ → κ → A), (∀ i (n : ℕ), {j | c i j ∉ (bk.J ^ n).map s}.Finite) → ∀ (h : ℕ) (V : κ → Disc l (s X) bk.ρ₀), Filter.Tendsto V Filter.cofinite (nhds 0) → (∀ j, HasSum (fun i => Φ (V i) * toDisc l (s X) bk.ρ₀ (c i j)) (toDisc l (s X) bk.ρ₀ (s bk.E) ^ h * V j)) → ∃ (k : ℕ) (v : κ → A), (∀ j, toDisc l (s X) bk.ρ₀ (v j) = (l : Disc l (s X) bk.ρ₀) ^ k * V j) ∧ ∀ n : ℕ, {j | v j ∉ (bk.J ^ n).map s}.Finite := by
  first | exact @GlobalTheory.BSP.exists_bounded_of_phi_equation | exact GlobalTheory.BSP.exists_bounded_of_phi_equation | (intros; apply GlobalTheory.BSP.exists_bounded_of_phi_equation <;> assumption)
end _root_.GlobalTheory.T
