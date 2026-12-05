-- Prove2me | solution 1 for GlobalTheory.Mem.Top.V4.Model.del_of_over
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:09:54.834199+00:00
-- url     : https://prove2.me/submissions/3d4d009c-80a7-40dd-8997-63ebfdf71981

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsMuIsRamified
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Definitions.hex_6e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsParametersOver
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulMemOfSpan
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourMulRootLt
import Definitions.hex_e4.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStagesClauses
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_Mem_card_Tau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4 GlobalTheory.Mem.Top.V4.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
theorem solution (K : Ctx) (X : Stages) (hO : K.Over X.B.toPre) : X.S.s.Del = (Delv K.s K.cD : ℚ) := by
  have hk : 0 + 1 < X.B.R.k - 1 := by have := X.B.R.m_add_three_le_k; have := X.B.R.two_le_m; omega
  have hne : Nonempty (Tau X.B.R) := Fintype.card_pos_iff.1 (by rw [card_Tau X.B.host]; unfold Ranks.f Ranks.n; positivity)
  obtain ⟨τ⟩ := hne
  have h1 := X.S.s.cloud_gap X.B.u₀ τ 0 hk
  have key : ∀ (P : Pre), K.Over P → ∀ (τ : Tau P.R) (h : 0 + 1 < P.R.k - 1),
      (P.hcW P.u₀ τ).v ⟨0, by omega⟩ - (P.hcW P.u₀ τ).v ⟨0 + 1, h⟩ = 4 * (Delv K.s K.cD : ℚ) := by
    rintro _ ⟨sp, hT, hY, hA, hV, hz, rfl, -⟩ τ h
    have a := (K.ok.hc K.P.u₀).1 τ ⟨0, by exact lt_of_le_of_lt (Nat.zero_le _) h⟩
    have b := (K.ok.hc K.P.u₀).1 τ ⟨0 + 1, h⟩
    have h' : 0 + 1 < K.P.R.k - 1 := h
    have e : ((K.P.R.k - 2 - 0 : ℕ) : ℚ) = ((K.P.R.k - 2 - (0 + 1) : ℕ) : ℚ) + 1 := by
      exact_mod_cast (by omega : K.P.R.k - 2 - 0 = K.P.R.k - 2 - (0 + 1) + 1)
    refine (congrArg₂ (· - ·) a b).trans ?_
    simp only [e]
    ring
  have h2 := key _ hO τ hk
  rw [h2] at h1
  linarith
