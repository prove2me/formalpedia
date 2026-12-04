-- Prove2me | solution 1 for Formalism.L2.Col.heckeOperator_adjoint_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:47:10.490172+00:00
-- url     : https://prove2.me/submissions/635af0a9-7474-4cfb-8d32-e6ff434056c5

import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_d4.hex_5d.Def_Formalism_LocalToGlobal_Columns_AnisotropicOfPositiveDefinite
import Theorems.hex_9e.hex_2a.Thm_Formalism_L2_Col_mem_neighbour_iff_conj
import Theorems.hex_87.hex_d2.Thm_Formalism_L2_Col_neighbour_smul_iff
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_4d.hex_bb.Thm_Formalism_L2_Col_LocOp_ofNbr_adjoint
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
namespace Formalism.L2.Col
theorem _root_.solution (c : DecoPts S E n ST SG) (h : S.Ok) (P : HeightOneSpectrum (𝓞 E)) (i : ℕ) (φ ψ : S.EqFun) :
    S.ip h ((heckeD c P.asIdeal i).op φ) ψ = S.ip h φ ((heckeD c (conjPrime₂ P).asIdeal i).op ψ) := by
  have key := LocOp.ofNbr_adjoint (S := S) (S' := S) h h (MulEquiv.refl S.G) (c.nb P.asIdeal i)
    (c.nb (conjPrime₂ P).asIdeal i) LinearMap.id LinearMap.id (fun g d' d => neighbour_smul_iff c _ i g d' d) (fun _ _ => rfl)
    (fun g d d' => neighbour_smul_iff c _ i g d d') (fun _ _ => rfl) (fun d d' => mem_neighbour_iff_conj c P i d d') Iff.rfl
    (fun _ _ => rfl) S.outSec S.outSec φ ψ
  exact key
end Formalism.L2.Col
