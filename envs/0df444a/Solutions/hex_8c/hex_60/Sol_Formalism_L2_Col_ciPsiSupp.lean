-- Prove2me | solution 1 for Formalism.L2.Col.ciPsiSupp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:34:00.526673+00:00
-- url     : https://prove2.me/submissions/5b3a9ee1-3b94-4821-864e-047f7aedf542

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_44.hex_9a.Thm_Formalism_L2_Col_ciPhiG_int
import Theorems.hex_85.hex_4e.Thm_Formalism_L2_Col_ciMemG
import Theorems.hex_2e.hex_2b.Thm_Formalism_L2_Col_ciEntB_join0
import Theorems.hex_23.hex_50.Thm_Formalism_L2_Col_ciPsiAt_eq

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
  {mq : ℕ → rowSG Pr sel (mu0 X.F X.E X.K S) → X.K}
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (_hX : X.Ok) (_hPr : Pr.Ok) (al : (ciIdx Ch (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K))).β 0)
    (P : rowSG Pr sel (mu0 X.F X.E X.K S)) (x₀ : HomE X.E (Examples₂.R0.N 0) (Examples₂.R0.N (0 + 1))) (y' : Sp X.E (Examples₂.R0.N (0 + 1)))
    (hne : PsiAt Ch sel (mu0 X.F X.E X.K S) (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq) 0 P
      ((ciIdx Ch (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K))).h 0 al P) x₀ y' ≠ 0)
    (i : Fin (Examples₂.R0.N (0 + 1))) :
    IntAt P.1 ((qOf P.1 : X.E) ^ (if P.1 ∈ Pr.vGs then 1 else (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq).M) * y' i) := by
  rw [if_pos (ciMemG sel S P), pow_one]
  obtain ⟨cK, hcK⟩ := ciPsiAt_eq Ch sel S P
  have hne' : LocE.PhiG (P := P.1) (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) false Examples₂.R0.k Examples₂.R0.r Examples₂.R0.t (0 + 1) (cOf Examples₂.R0 0)
      (Examples₂.R0.N 0) (cOf Examples₂.R0 (0 + 1)) (Examples₂.R0.N (0 + 1)) (joinCol x₀ y') ≠ 0 := by
    intro h0
    apply hne
    show PsiAt Ch sel (mu0 X.F X.E X.K S) (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq) 0 P 1 x₀ y' = 0
    rw [hcK, h0, mul_zero]
  have h1 := ciPhiG_int _ _ _ (joinCol x₀ y') hne' i.1 (Examples₂.R0.N 0) (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)) (by decide)
  rw [ciEntB_join0 _ x₀ y' i.2 (le_refl _), dif_neg (lt_irrefl _)] at h1
  exact h1
end Formalism.L2.Col
