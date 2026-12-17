-- Prove2me | solution 1 for GlobalTheory.EigArith.exists_common_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:15:04.331424+00:00
-- url     : https://prove2.me/submissions/a27b1de9-9c24-4d89-8ad3-b99729f4fbb1

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrimeStatement
import Definitions.hex_d1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTriangularDecompositionStatement
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorIntegralCompletionStatement
import Definitions.hex_0e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBoundStatement
import Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeLatticeSymplecticBasis
import Theorems.hex_2a.hex_bd.Thm_GlobalTheory_EigArith_exists_common
import Theorems.hex_25.hex_cf.Thm_GlobalTheory_EigArith_exists_den
import Theorems.hex_6b.hex_25.Thm_Formalism_L2_LamCM_A2_exists_den
import Theorems.hex_bf.hex_f5.Thm_Formalism_L2_Pj_DatLin_exists_den
import Theorems.hex_29.hex_84.Thm_GlobalTheory_ArcPointDescent_exists_common
import Theorems.hex_77.hex_5c.Thm_GlobalTheory_InvExt_exists_common
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Recombine_exists_common
import Theorems.hex_8e.hex_76.Thm_GlobalTheory_SW_CharLink_exists_den
import Theorems.hex_79.hex_64.Thm_GlobalTheory_SW_FourierJ_exists_den
import Theorems.hex_c2.hex_3f.Thm_GlobalTheory_SW_LinChange_exists_den
import Theorems.hex_fe.hex_df.Thm_GlobalTheory_ZM_UnivProp_exists_common
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigArith
open Matrix
variable {F : Type} [Field F]
namespace GlobalTheory.EigArith
theorem _root_.solution [NumberField F] {κ : Type} [Fintype κ] (x : κ → F) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ k, IsIntegral ℤ ((n : F) * x k) :=
  exists_common (fun n => n ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) x fun k => exists_den (x k)
end GlobalTheory.EigArith
