-- Prove2me | solution 1 for GlobalTheory.CoefSpace.continuous_HV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:13:31.610834+00:00
-- url     : https://prove2.me/submissions/6fd1f172-d725-4575-b676-15be2588215b

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_ed.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousActP
import Theorems.hex_b4.hex_98.Thm_GlobalTheory_CoefSpace_continuous_actP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoefSpace
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
open scoped ComplexOrder InnerProductSpace
variable {ι : Type} [Fintype ι] {n : ℕ}
variable (lam : ι → DomWeight n) (B : ι → GL (Fin n) ℂ)
namespace GlobalTheory.CoefSpace
theorem _root_.solution {X : Type} [TopologicalSpace X] (g : X → ι → GL (Fin n) ℂ)
    (hg : ∀ τ, Continuous fun x => (g x τ : Matrix (Fin n) (Fin n) ℂ)) (v : HV lam B) :
    Continuous (X := X) (Y := HV lam B) fun x => rhoK lam (g x) v := by
  have : (fun x => (rhoK lam (g x) v : HV lam B)) = fun x => ∑ i,
      pairP lam (gramOf B) (Subtype.val (stdOrthonormalBasis ℂ (HV lam B) i)) (actP lam (g x) (Subtype.val v)) •
        stdOrthonormalBasis ℂ (HV lam B) i := by
    funext x
    exact ((stdOrthonormalBasis ℂ (HV lam B)).sum_repr' _).symm
  rw [this]
  exact continuous_finset_sum _ fun i _ => (continuous_actP lam g hg _ _).smul continuous_const
end GlobalTheory.CoefSpace
