-- Prove2me | solution 1 for Formalism.L2.AtG.EntryG.term_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:00.678228+00:00
-- url     : https://prove2.me/submissions/416474a7-8d3e-4d89-a848-604ca245baad

import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_87.hex_36.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementKer
import Definitions.hex_50.hex_50.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ColumnBoundOfPaths
import Definitions.hex_ee.hex_d8.Def_Formalism_LocalToGlobal_ExponentGrids_IntegerShiftClosedExponent
import Definitions.hex_aa.hex_4e.Def_Formalism_LocalToGlobal_ExponentGrids_EntryG
import Theorems.hex_0f.hex_f4.Thm_Formalism_L2_AtG_EntryG_norm_p_pos
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.AtG Formalism.L2.AtG.EntryG
open Formalism.L2.Col (Fields Sp HomE homAt divLat IsSdLat)
open Formalism.L2.Ker (Amb DVar)
open Formalism.L2.AlgTh (KerStd SplitS JetAtSplit IsQInt GAt)
open Formalism.DivisionValues (vw PlOver)
open Formalism.L2.Indef (DefBase DefSide DefCols)
open Formalism.L2.DIV (PathData EmbAt IsExpansion ColsInt RowsInt LastInt UnitsInt StabDvd)
open Formalism.AtG (PerBd colRhs)
variable {X : Fields} {p : ℕ} [Fact p.Prime] {a b : ℕ}
namespace Formalism.L2.AtG.EntryG
theorem _root_.solution (hJ : JetAtSplit) (A : Amb X) (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < A.d) (lam : ℂ) (hlam : lam ≠ 0)
    (ι : ℂ ≃+* ℂ_[p]) (ϖ : ℂ) (pE : 𝓞 X.E) (hp2 : p ≠ 2) (hpd : ¬ p ∣ A.d) (hϖ : IsQInt A.d ϖ) (hϖϖ : ϖ * conj ϖ = (p : ℂ))
    {D : ℕ} {e : ℝ} {T : Term X p a b} (hT : T.Ok A a₀ b₀ c₀ ha hd lam hlam ι ϖ pE D e) :
    ‖T.val A ι‖ * ‖ι (conj ϖ)‖ ^ D * ‖(p : ℂ_[p])‖ ^ (((Fintype.card X.Tau * b * a : ℕ) : ℝ) - e) ≤ 1 := by
  obtain ⟨hc, hs, hx, hK, hN, hN', hLa, hS, hc0, hcp, hxd, hm⟩ := hT
  have hj := hJ X A a b T.S T.N T.N' a₀ b₀ c₀ ha hd lam hlam p ι hp2 hpd hK hN hN' hLa ϖ pE hϖ hϖϖ hS T.c' T.x hc0 hcp hxd T.m
  rw [hm] at hj
  have hp0 := norm_p_pos (p := p)
  have hval : ‖T.val A ι‖ ≤ ‖(p : ℂ_[p])‖ ^ e * ‖ι (A.σ₀ (A.jetK T.S T.N T.N' (p * T.c') T.x T.m))‖ := by
    unfold Term.val
    rw [norm_mul, norm_mul, norm_mul]
    have h1 : ‖T.coef‖ * ‖ι (A.σ₀ T.scal)‖ ≤ 1 :=
      (mul_le_mul hc hs (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
    calc ‖T.coef‖ * ‖ι (A.σ₀ T.scal)‖ * ‖ι (A.σ₀ T.xi)‖ * ‖ι (A.σ₀ (A.jetK T.S T.N T.N' (p * T.c') T.x T.m))‖
        ≤ 1 * ‖(p : ℂ_[p])‖ ^ e * ‖ι (A.σ₀ (A.jetK T.S T.N T.N' (p * T.c') T.x T.m))‖ := by
          gcongr
      _ = ‖(p : ℂ_[p])‖ ^ e * ‖ι (A.σ₀ (A.jetK T.S T.N T.N' (p * T.c') T.x T.m))‖ := by ring
  have hsplit : ‖(p : ℂ_[p])‖ ^ e * ‖(p : ℂ_[p])‖ ^ (((Fintype.card X.Tau * b * a : ℕ) : ℝ) - e) =
      ‖(p : ℂ_[p])‖ ^ (Fintype.card X.Tau * b * a) := by
    rw [← Real.rpow_add hp0, add_sub_cancel, Real.rpow_natCast]
  have hR0 : 0 ≤ ‖(p : ℂ_[p])‖ ^ (((Fintype.card X.Tau * b * a : ℕ) : ℝ) - e) := Real.rpow_nonneg hp0.le _
  calc ‖T.val A ι‖ * ‖ι (conj ϖ)‖ ^ D * ‖(p : ℂ_[p])‖ ^ (((Fintype.card X.Tau * b * a : ℕ) : ℝ) - e)
      ≤ (‖(p : ℂ_[p])‖ ^ e * ‖ι (A.σ₀ (A.jetK T.S T.N T.N' (p * T.c') T.x T.m))‖) * ‖ι (conj ϖ)‖ ^ D *
          ‖(p : ℂ_[p])‖ ^ (((Fintype.card X.Tau * b * a : ℕ) : ℝ) - e) := by gcongr
    _ = ‖ι (A.σ₀ (A.jetK T.S T.N T.N' (p * T.c') T.x T.m))‖ * ‖ι (conj ϖ)‖ ^ D *
          (‖(p : ℂ_[p])‖ ^ e * ‖(p : ℂ_[p])‖ ^ (((Fintype.card X.Tau * b * a : ℕ) : ℝ) - e)) := by ring
    _ = ‖ι (A.σ₀ (A.jetK T.S T.N T.N' (p * T.c') T.x T.m))‖ * ‖ι (conj ϖ)‖ ^ D *
          ‖(p : ℂ_[p])‖ ^ (Fintype.card X.Tau * b * a) := by rw [hsplit]
    _ ≤ 1 := hj
end Formalism.L2.AtG.EntryG
