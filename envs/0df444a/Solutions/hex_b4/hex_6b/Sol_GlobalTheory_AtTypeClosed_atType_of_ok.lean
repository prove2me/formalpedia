-- Prove2me | solution 1 for GlobalTheory.AtTypeClosed.atType_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:06:52.521033+00:00
-- url     : https://prove2.me/submissions/2093b702-f548-48ac-90df-d50f858afa20

import Mathlib
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAtTypeAndOrd
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
import Theorems.hex_81.hex_0b.Thm_Formalism_L2_Col_ciCst_ok
import Theorems.hex_85.hex_4e.Thm_Formalism_L2_Col_ciMemG
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_0b.hex_fb.Thm_GlobalTheory_AtTypeExists_exists_atType
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Unram
variable {X : Fields} {Pr : Primes X}
end Unram
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Unram
variable {X : Fields} {Pr : Primes X}
end Unram
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Cst
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
end Cst
end Formalism.L2.Col
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.AtTypeClosed
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
variable {X : Fields} {Pr : Primes X}
theorem solution (hX : X.Ok) (hPr : Pr.Ok) {R : Ranks} {Ch : Chars X Pr R.m} (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (σ₀ : X.K →+* ℂ)
    (P : rowSG Pr sel (mu0 X.F X.E X.K S₀)) :
    ∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k) (_ : IsNonarchimedeanLocalField k) (ι : X.E →+* k)
      (S : SymData k (R.m - 2) R.k), AtType Ch sel (mu0 X.F X.E X.K S₀) (cstSym Ch _) σ₀ P ι S := by
  have hP := ciMemG sel S₀ P
  have h2 := R.two_le_m
  have hc : (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S₀)) (fun _ _ => 1)).Ok :=
    ciCst_ok hPr hCh (fun Q hQ => ciMemG sel S₀ ⟨Q, hQ⟩) (fun Q hQ => h4 Q (ciMemG sel S₀ ⟨Q, hQ⟩))
  refine GlobalTheory.AtTypeExists.exists_atType X Pr R Ch sel S₀ _ _ σ₀ P _ hP (by omega)
    ⟨hc.psi_add, hc.psi_int, hc.psi_ne, hc.D_pos, hc.sq_sq, hc.M_pos, ?_, hc.M_le_B, hc.B_pos⟩ rfl le_rfl (fun a ha => ?_)
    (ciQ_notMem_sq hX hPr hP)
  · change 1 ≤ R.m
    omega
  · have hq0 : (qOf P.1 : X.E) ≠ 0 := by exact_mod_cast (ciQOf_prime hPr hP).ne_zero
    change ciPsi Ch P _ = _
    unfold ciPsi
    rw [mul_div_cancel₀ _ hq0, if_pos ha]
