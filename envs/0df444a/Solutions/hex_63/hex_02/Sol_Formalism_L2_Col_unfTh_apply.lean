-- Prove2me | solution 1 for Formalism.L2.Col.unfTh_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:42:44.052263+00:00
-- url     : https://prove2.me/submissions/d21f261a-df13-4d78-b687-a93b0207024a

import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Theorems.hex_ba.hex_45.Thm_Formalism_L2_Ker_jetMap_eval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
variable {X : Fields}
namespace Formalism.L2.Col
theorem _root_.solution (σ₀ : X.K →+* ℂ) (cD : X.Tau → ℂ) {a b : ℕ} (Θ : VCx X.Tau a b → ℂ) (Q : Pol ℂ X.Tau a) (y' : FrS X σ₀ b) :
    unfTh σ₀ cD Θ (polFn σ₀ a Q) y' =
      ∑ α ∈ (polDx cD (fun x : X.Tau × Fin b × Fin b => y'.1 x.1 x.2.1 x.2.2) Q).support,
        coeff α (polDx cD (fun x : X.Tau × Fin b × Fin b => y'.1 x.1 x.2.1 x.2.2) Q) * derivAt0 Θ α := by
  rw [unfTh_polFn, polFn_apply, jetMap_eval]
end Formalism.L2.Col
