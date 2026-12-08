-- Prove2me | solution 3 for Formalism.L2.DIV.du_tauLat_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:14:29.670183+00:00
-- url     : https://prove2.me/submissions/b2b8d9f4-5dff-402d-b557-f0029148751d

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {n : ℕ}
theorem solution {ι : Type} (emb : ι → E →+* K) (τ : ι) (L : Submodule (𝓞 E) (Fin n → E)) :
    tauLat emb τ L = du_tl (emb τ) L := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold tauLat; try unfold emb; try unfold du_tl; first | rfl | omega | ring | norm_num | simp_all | grind)
