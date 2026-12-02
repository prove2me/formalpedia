-- Prove2me | solution 1 for P2M_Formalism_L2_Pj_abelian__cm_frame_53e422960458
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:16:32.081173+00:00
-- url     : https://prove2.me/submissions/14302767-9a3c-4d19-8bbf-190846b431dc

import Definitions.hex_fc.hex_c9.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_D6P4Statement
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_33.hex_71.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkFD
import Theorems.hex_86.hex_ca.Thm_Formalism_L2_Pj_FundamentalDomainD5_t41H_statement
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_03.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlagSpanBounds_maj_nonneg
import Theorems.hex_4a.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_maj_nonneg
import Theorems.hex_65.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_maj_nonneg
import Theorems.hex_d4.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_FD_maxBound_holds
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.abelian₂
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace Formalism.L2.Pj.abelian₂
theorem _root_.solution (Xx : DataX E r) (la : Wt Xx.Ψ r) (P : Frame Xx.Ψ r → ℂ) (z0 : Frame Xx.Ψ r) (M w : ℝ)
    (hSS : P ∈ Xx.SS la) (hM : 0 < M) (hw : (∑ τ, Xx.spread la τ) ≤ w) (hw1 : 1 ≤ w) (hr : 0 < r)
    (htr : ∀ v ∈ Xx.L', herm Xx.Gm v v = 0 → ∀ b : E, cc b = b → IsIntegral ℤ b →
      ∃ γ ∈ Xx.Γ, Xx.χ la γ = 1 ∧
        ∀ τ : Xx.Ψ, (γ : Matrix (Fin r) (Fin r) E).map τ.1 = Xx.flowMat v τ ((M : ℂ) * τ.1 b))
    (hz0 : z0 ∈ Xx.dom) (hhalf : ∀ x ∈ Xx.dom, Xx.pnorm la P x ≤ 2 * Xx.pnorm la P z0)
    (hpos : 0 < Xx.pnorm la P z0) :
    ∃ (x : Frame Xx.Ψ r) (lam : Fin r → Fin r → E), x ∈ Xx.dom ∧
      LamBasis Xx (frameBasisRadius r Xx.p0 (fdeg E) (dE E) (Real.sqrt (epStar M (fdeg E) w Xx.k0))
        (3 * frameRadius w r / 5)) x lam ∧
      P x ≠ 0 ∧ ∀ τ v, Xx.maj x τ v ≤ 2 * Xx.maj z0 τ v := by
  have hmax := maxBound_holds r Xx la P M w hSS hM hw (by linarith) htr z0 hz0 hhalf hpos
  have hfw : 0 < (fdeg E : ℝ) * w + 2 := by
    have := (Nat.cast_nonneg (fdeg E) : (0 : ℝ) ≤ fdeg E)
    nlinarith
  have hep0 : 0 < epStar M (fdeg E) w Xx.k0 := by
    refine lt_min one_pos (div_pos Real.pi_pos ?_)
    have := Xx.minWeight_pos
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hep1 : epStar M (fdeg E) w Xx.k0 ≤ 1 := min_le_left _ _
  refine Formalism.L2.Pj.FundamentalDomainD5.t41H_statement r Xx la P z0 (Real.sqrt (epStar M (fdeg E) w Xx.k0)) w hSS.1.1 hz0
    hhalf hpos hw hw1 hr (Real.sqrt_pos.2 hep0) (Real.sqrt_le_one.2 hep1) ?_
  intro v hv hv0
  obtain ⟨τ, hτ⟩ := hmax v hv hv0
  rw [Real.sq_sqrt hep0.le]
  exact hτ.trans (Finset.single_le_sum (f := fun τ => Xx.maj z0 τ (Data.emb τ.1 v))
    (fun τ _ => MajorantConjugateTransfer.maj_nonneg Xx.toData hz0 τ _) (Finset.mem_univ τ))
end Formalism.L2.Pj.abelian₂
