-- Prove2me | solution 1 for Formalism.L2.Ker.rowTy_inv_lamQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:41:34.827486+00:00
-- url     : https://prove2.me/submissions/ce04f5e6-8574-4149-90b8-683f8fe29486

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_aa.hex_b7.Thm_Formalism_MainNotions_GL3Columns_IsRatU_inv
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
open Classical
namespace Formalism.L2.Ker
theorem _root_.solution (P : LevFam X.E X.K R.r Pr.vGs) (w : rowSG Pr sel mu) (hw : w.1 ∉ Pr.vGs)
    (H : GL (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)) (hH : H ∈ ((rowTy Ch sel mu P).inv w).H) :
    ∃ hH' : H ∈ HQ (𝓞 X.E ⧸ w.1.asIdeal) (R.N R.m - 1) R.r (R.m * R.t),
      ((rowTy Ch sel mu P).inv w).lam ⟨H, hH⟩ =
        lamQ (resChar (mu : Chr X.F X.E X.K) w.1) (R.N R.m - 1) R.r (R.m * R.t) ⟨H, hH'⟩ := by
  have e : rowTy Ch sel mu P w = rowTyQ R (mu : Chr X.F X.E X.K) (QE sel (mu : Chr X.F X.E X.K))
      ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩ := LevFam.glue_of_not _ _ w hw
  revert hH
  show ∀ hH : H ∈ ((rowTy Ch sel mu P w).inv).H, ∃ hH' : H ∈ HQ (𝓞 X.E ⧸ w.1.asIdeal) (R.N R.m - 1) R.r (R.m * R.t),
    ((rowTy Ch sel mu P w).inv).lam ⟨H, hH⟩ = lamQ (resChar (mu : Chr X.F X.E X.K) w.1) (R.N R.m - 1) R.r (R.m * R.t) ⟨H, hH'⟩
  rw [e]
  intro hH
  refine ⟨hH, ?_⟩
  show ((lamQP (mu : Chr X.F X.E X.K) w.1 (R.N R.m - 1) R.r (R.m * R.t))⁻¹)⁻¹ ⟨H, hH⟩ = _
  rw [inv_inv]
  rfl
end Formalism.L2.Ker
