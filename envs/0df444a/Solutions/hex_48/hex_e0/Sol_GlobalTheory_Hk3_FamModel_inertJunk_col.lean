-- Prove2me | solution 1 for GlobalTheory.Hk3.FamModel.inertJunk_col
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:26:00.512681+00:00
-- url     : https://prove2.me/submissions/29c008da-5afe-43b3-b58d-dfdc0e6516fc

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdAllAway
import Definitions.hex_64.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotGoodGenericSign
import Theorems.hex_3a.hex_64.Thm_Formalism_L2_Col_mtKOk
import Theorems.hex_3d.hex_b3.Thm_Formalism_L2_Col_mtildeKOk
import Theorems.hex_2d.hex_dc.Thm_GlobalTheory_Hk3_FamModel_csd_zero_or
import Theorems.hex_34.hex_8d.Thm_GlobalTheory_Hk3_FamModel_rank_rows
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.FamModel
open Formalism.L2.Col
theorem solution {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
    (v0 : InfinitePlace X.K) (TU : Finset (Tup X.F X.E X.K S))
    (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
    (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
    (trIv : Fin R.m → (Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) → Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) :
    InertJunk (colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv) where
  R t Q s := by
    rcases csd_zero_or (Col.mtildeKGSD W Ch sel t.1) (Col.mtildeKOk W Ch sel t.1 hX) (formPts _ _) Pr.vGs S0 Q s with
      h | ⟨y, hy, hyeq⟩
    · exact Or.inl h
    · refine Or.inr ⟨y, ?_, hyeq⟩
      show Col.InertTypeOk (R.r + R.m * R.t) y
      rw [← rank_rows R]
      exact hy
  L j t Q s := by
    rcases csd_zero_or (Col.mtKGSD W Ch sel t.1 (j.1 + 1)) (Col.mtKOk W Ch sel t.1 hX (j.1 + 1)) (formPts _ _) Pr.vGs S0
        Q s with h | ⟨y, hy, hyeq⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, hyeq⟩
