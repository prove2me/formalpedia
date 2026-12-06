-- Prove2me | solution 1 for GlobalTheory.RunIn.Check.exists_gamAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:20:51.103777+00:00
-- url     : https://prove2.me/submissions/3674d812-1e79-4b94-aa8e-ad8a72002e4b

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
import Theorems.hex_fd.hex_99.Thm_GlobalTheory_FrameUnif_exists_unf_hasPrinc
import Theorems.hex_94.hex_38.Thm_GlobalTheory_RunIn_Check_exists_xi
import Theorems.hex_c8.hex_57.Thm_GlobalTheory_exists_herm_coord_of_datum
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions MvPolynomial NumberField IsDedekindDomain
namespace Formalism.L2.Geo
end Formalism.L2.Geo
end
end
section
noncomputable section
open Formalism.BasicNotions MvPolynomial NumberField IsDedekindDomain
namespace Formalism.L2.Geo
end Formalism.L2.Geo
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
noncomputable section
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.Check
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {D : D7}
theorem solution (T : Core D) (hQ : T.Q.Pins) : ∃ T' : Core D, T'.Q = T.Q ∧ GamAt T' ∧
    ∀ j, InR D j → ∀ σ, GoodEmb T'.Q.c σ → IsUnf (T'.U j σ) ∧ Nonempty (T'.U j σ).Comp := by
  obtain ⟨ξ, hξ, hξ0, hneg⟩ := exists_xi T.Q.H
  have hex : ∀ j (σ : T.Q.c.F →+* ℂ), ∃ (U : Unf (T.Q.Xo j) T.Q.c σ D.R.r) (_ : Σ k, Frame (U.X k).Ψ D.R.r),
      InR D j → GoodEmb T.Q.c σ → IsUnf U ∧ Nonempty U.Comp ∧
      GlobalTheory.FrameNorm.HasPrinc (⟨U.Comp, U.X, U.un⟩ : Formalism.L2.PjFree.Unf _ _ σ _) T.Q.l.M := by
    intro j σ
    by_cases h : InR D j ∧ GoodEmb T.Q.c σ
    · obtain ⟨hj, hσ⟩ := h
      have hr : D.R.r = (T.Q.Dw j).p + (T.Q.Dw j).q := by
        rw [(hQ.2.2.2 j hj).1, (hQ.2.2.2 j hj).2.1, Formalism.L2.Geo.sigW_sum D hj.1 hj.2]
      obtain ⟨Gm, φ, hφ⟩ := GlobalTheory.exists_herm_coord_of_datum _ T.Q.H (T.Q.Dw j) (-ξ)
        (by have : cc (-ξ) = -cc ξ := by simp [cc]
            rw [this, hξ]) (neg_ne_zero.2 hξ0) _ hr
      obtain ⟨U, hU, hP, ⟨k⟩, -⟩ := GlobalTheory.FrameUnif.exists_unf_hasPrinc _ T.Q.H (T.Q.Dw j) T.Q.l (T.Q.Xo j) T.Q.c σ
        D.R.r ξ Gm φ (by have := Formalism.L2.Geo.two_le_r D; omega) hσ hξ hneg hφ
      have hM : T.Q.l.M' = T.Q.l.M := by rw [Level.M', hQ.2.1.2, Nat.lcm_one_right]
      exact ⟨⟨U.Comp, U.X, U.un⟩, ⟨k, 0⟩, fun _ _ => ⟨hU, ⟨k⟩, hM ▸ hP⟩⟩
    · exact ⟨T.U j σ, T.dict j σ 1, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose U d hU using hex
  exact ⟨⟨T.Q, U, T.V, fun j σ _ => d j σ, T.mu, T.Kf, T.pb⟩, rfl, fun j hj σ hσ => (hU j σ hj hσ).2.2,
    fun j hj σ hσ => ⟨(hU j σ hj hσ).1, (hU j σ hj hσ).2.1⟩⟩
