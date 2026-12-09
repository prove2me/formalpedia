-- Prove2me | solution 1 for Formalism.L2.Ker.locChr_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:38:07.345437+00:00
-- url     : https://prove2.me/submissions/26c6467d-8df9-46d5-89ad-f613deaa15a0

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_bf.hex_48.Thm_Formalism_L2_Ker_levFam_chr_apply_coe
import Theorems.hex_eb.hex_5e.Thm_Formalism_L2_Ker_prod_uSG_dite
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_bc.hex_d9.Thm_P2M_Formalism_L2_Ker_piChar_apply_coe__5d5342a62d9e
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
variable {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S)
open Classical
namespace Formalism.L2.Ker
theorem _root_.solution (hS : QSep Pr sel mu) {n : ℕ} (Λ : LevFam X.E X.K n Pr.vGs) (Θ : LevQFam X.E X.K n (QE sel (mu : Chr X.F X.E X.K)))
    (g : FrmG Λ Θ) : ((Λ.chr g.2.1 * Θ.chr g.2.2 : X.Kˣ) : X.K) = ∏ w : rowSG Pr sel mu, locChr sel mu Λ Θ g w := by
  have h := prod_uSG_dite hS
    (fun w => (((Λ w).lam ⟨(g.2.1 : GLG X.E n Pr.vGs) w, g.2.1.2 _ (Set.mem_univ _)⟩ : X.Kˣ) : X.K))
    (fun Q => (((Θ Q).lam ⟨(g.2.2 : GLQ X.E n (QE sel (mu : Chr X.F X.E X.K))) Q, g.2.2.2 _ (Set.mem_univ _)⟩ : X.Kˣ) : X.K))
  have hq : ((Θ.chr g.2.2 : X.Kˣ) : X.K) =
      ∏ Q, (((Θ Q).lam ⟨(g.2.2 : GLQ X.E n (QE sel (mu : Chr X.F X.E X.K))) Q, g.2.2.2 _ (Set.mem_univ _)⟩ : X.Kˣ) : X.K) :=
    piChar_apply_coe' _ _ g.2.2
  rw [Units.val_mul, levFam_chr_apply_coe, hq]
  exact h.symm
end Formalism.L2.Ker
