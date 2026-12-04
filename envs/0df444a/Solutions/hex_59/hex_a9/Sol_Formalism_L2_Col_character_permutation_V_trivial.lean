-- Prove2me | solution 1 for Formalism.L2.Col.character_permutation_V_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:47:06.480411+00:00
-- url     : https://prove2.me/submissions/5e474587-f704-4813-a9f5-afc12927c1fb

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
import Theorems.hex_92.hex_a1.Thm_Formalism_L2_Col_levelCharacter_permutation_eq_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_30.hex_21.Thm_Formalism_L2_Col_XiSign_prod
import Theorems.hex_e3.hex_f9.Thm_Formalism_L2_Col_nz_chiAt_sgn
import Theorems.hex_43.hex_12.Thm_Formalism_L2_Col_nz_lamQ_ev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (hCh : Ch.Ok) (hξ : XiSign Pr sel (mu : Chr X.F X.E X.K)) (j : ℕ) (s : Equiv.Perm (Fin R.nV))
    (hfix : ∀ b : Fin R.nV, b.val < R.r → s b = b)
    (hco : ∀ b : Fin R.nV, coarse R.r [R.t] (s b).val = coarse R.r [R.t] b.val)
    (h : ↥(mtTyKK Ch sel mu j).inv.grp) (hh : ∀ w, h.1 w = permGL _ s) : (mtTyKK Ch sel mu j).inv.chr h = 1 := by
  obtain ⟨ε, hε⟩ := nz_lamQ_ev (K := X.K) (a := R.r) (b := R.t) (le_refl R.nV) s hfix
  have key : ∀ w : rowSG Pr sel mu, ((mtTyKK Ch sel mu j).inv w).ev (h.1 w) =
      (if w.1 ∈ Pr.vGs then (1 : X.Kˣ) else resChar (mu : Chr X.F X.E X.K) w.1 (sgnU _ ε))⁻¹ := by
    intro w
    rw [hh w]
    show ((mtTyKK Ch sel mu j w).inv).ev _ = _
    rw [Lev.inv_ev]
    by_cases hw : w.1 ∈ Pr.vGs
    · rw [if_pos hw, mtTyKK, LevFam.glue_of_mem _ _ w hw]
      show ((⟨HK R.nV _ R.r [R.t], lamK (fun _ => (chiAt Ch ⟨w.1, hw⟩ (j - 1))⁻¹) R.nV R.r [R.t]⟩ :
        Lev _ X.K _).ev _)⁻¹ = 1⁻¹
      rw [levelCharacter_permutation_eq_one _ _ s hfix hco (fun _ ε' => by rw [MonoidHom.inv_apply, nz_chiAt_sgn hPr hCh ⟨w.1, hw⟩ (j - 1) ε', inv_one])]
    · rw [if_neg hw, mtTyKK, LevFam.glue_of_not _ _ w hw]
      show ((⟨HQ _ _ R.r R.t, lamQ (resChar (mu : Chr X.F X.E X.K) w.1) _ R.r R.t⟩ : Lev _ X.K _).ev _)⁻¹ = _
      rw [hε]
  rw [LevFam.chr_ev, Finset.prod_congr rfl fun w _ => key w, Finset.prod_inv_distrib, hξ.prod ε, inv_one]
end Formalism.L2.Col
