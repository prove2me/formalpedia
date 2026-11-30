-- Prove2me | solution 1 for GlobalTheory.DegAsm.TermPair.geom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:28:15.040124+00:00
-- url     : https://prove2.me/submissions/1d583317-819e-40b8-a27b-b35a61162297

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_60.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIota
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_83.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddedDatumOfTermDefiniteSpaceStatement
import Definitions.hex_91.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDefiniteSpaceIsometryOfAdaptedPairStatement
import Definitions.hex_a4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TripOfTerms
import Theorems.hex_46.hex_8f.Thm_Formalism_HermitianLatticeCounting_P_isotropicSpan_le_jointSpan_left
import Theorems.hex_03.hex_00.Thm_GlobalTheory_DegAsm_AdaptInv_sitesCommonSpace_v0_eq_Vp
import Theorems.hex_43.hex_05.Thm_GlobalTheory_DegAsm_AdaptInv_x_eq
import Theorems.hex_e9.hex_09.Thm_GlobalTheory_DegAsm_AdaptInv_xa_mono
import Theorems.hex_23.hex_b8.Thm_GlobalTheory_DegCnt_NF_geometry
import Theorems.hex_10.hex_39.Thm_GlobalTheory_ModIdent_isotropicSpan_le_jointSpan_left
import Theorems.hex_c5.hex_3c.Thm_GlobalTheory_ModIdent_orth_of_mem_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm GlobalTheory.DegAsm.TermPair
open GlobalTheory.ModIdent GlobalTheory.DegAsm.AdaptInv
variable {K V W : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  {H : HermSpace K V} {r : ℕ}
namespace GlobalTheory.DegAsm.TermPair
theorem _root_.solution [FiniteDimensional K V] (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) {F G : FlagD H r} {𝔡 : Ideal (𝓞 K)} {N : NF H r}
    (hN : Adapt F G 𝔡 N) :
    (∀ v ∈ F.X, (∀ w ∈ V0 F G, H.B v w = 0) → v ∈ G.X) ∧
    (∀ w : V, (∀ a : Fin (r + 1), H.B (F.e a) w = 0) → ∃ x ∈ F.X, ∀ v ∈ V0 F G, H.B v (w - x) = 0) := by
  obtain ⟨-, h, h'⟩ := hN
  obtain ⟨-, -, -, h1, -, -, -, hl, -⟩ := (GlobalTheory.DegCnt.NF.geometry K V H hK r N).1
  rw [sitesCommonSpace_v0_eq_Vp h h'] at h1 hl
  rw [x_eq h] at hl
  refine ⟨fun v hv hw => ?_, fun w hw => hl w fun a => ?_⟩
  · have := ((h1 v (isotropicSpan_le_jointSpan_left F G hv)).1 hw).2
    rwa [x_eq h'] at this
  · have k : N.F.e a - F.e a ∈ F.X := xa_mono F (Nat.le_of_lt_succ a.2) (h a)
    have := orth_of_mem_X F (fun b => hw b.castSucc) k
    rw [map_sub, LinearMap.sub_apply, hw a, sub_zero] at this
    exact this
end GlobalTheory.DegAsm.TermPair
