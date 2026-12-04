-- Prove2me | solution 1 for Formalism.L2.DIV.delAtr_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T18:01:02.418948+00:00
-- url     : https://prove2.me/submissions/6ca5e962-d467-4ac4-930d-36225bcb3034

import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c8.hex_43.Thm_Formalism_L2_DIV_nabDelLattice
import Theorems.hex_e4.hex_0b.Thm_Formalism_L2_DIV_dualFr_tauLat_isLattice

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
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (lam : ι → DomWeight n)

theorem solution (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.IsLattice E L) :
    Submodule.IsLattice K (delAtr emb lam L) := by
  exact (nabDelLattice (K := K) (ι := ι) (n := n) (lam := lam) (M := fun τ => dualFr (tauLat emb τ L))
    (fun τ => dualFr_tauLat_isLattice emb τ L hL)).2
