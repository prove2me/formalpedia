-- Prove2me | solution 1 for Formalism.L2.Ker.TE.atZero_subC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:46:28.343108+00:00
-- url     : https://prove2.me/submissions/1b14f488-1204-4036-8ba4-84702a0d8a1c

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_49.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BlockShape
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX
import Theorems.hex_8a.hex_db.Thm_Formalism_L2_Ker_TE_atZero_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TE
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}
namespace Formalism.L2.Ker.TE
theorem _root_.solution (G : VCx ι a b → ℂ) (hG : ContDiff ℂ ⊤ G) (L : VCx ι a b →ₗ[ℂ] VCx ι a b)
    (g : ι → Matrix (Fin a) (Fin a) ℂ) (h : ι → Matrix (Fin b) (Fin b) ℂ)
    (hL : ∀ k : DVar ι a b, L (coordX k) =
      ∑ p : Fin b × Fin a, (h k.1 p.1 k.2.1 * g k.1 k.2.2 p.2) • coordX ((k.1, p.1, p.2) : DVar ι a b))
    (P : MvPolynomial (DVar ι a b) ℂ) : atZero (fun z => G (L z)) P = atZero G (subC g h P) := by
  have h0 := atZero_comp (κ := Fin b × Fin a) G hG L (fun k p => h k.1 p.1 k.2.1 * g k.1 k.2.2 p.2)
    (fun k p => ((k.1, p.1, p.2) : DVar ι a b)) hL P
  unfold subC
  exact h0
end Formalism.L2.Ker.TE
