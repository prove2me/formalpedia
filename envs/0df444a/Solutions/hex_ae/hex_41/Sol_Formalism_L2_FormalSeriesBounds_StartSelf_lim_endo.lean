-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.StartSelf.lim_endo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:14:30.332858+00:00
-- url     : https://prove2.me/submissions/1c575740-5a05-4eaa-915c-825c2b52df41

import Definitions.hex_5b.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfEx
import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
import Definitions.hex_31.hex_f9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallMain
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Theorems.hex_22.hex_13.Thm_Formalism_L2_FormalSeriesBounds_StartSelf_actCv_of
import Theorems.hex_e0.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_comp1
import Theorems.hex_4a.hex_99.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_const_of_lim
import Theorems.hex_49.hex_cb.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_endomorphism_limit_integral
import Theorems.hex_f1.hex_b9.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_star_rel
import Theorems.hex_89.hex_60.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_tends_of_endomorphism_limit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0 RowTiePProj
open Formalism.L2.FormalSeriesBounds.StartSelf
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd d : ℕ}
namespace Formalism.L2.FormalSeriesBounds.StartSelf
theorem _root_.solution (Y : FBChart C V O dd) (em : ZMod d → (O →+* C)) (hemI : ∀ a x, V.Ge 0 (em a x)) (sh : ZMod d)
    (hconj : ∀ a x, em a (star x) = em (a + sh) x) (ε : O) (hε : ∃ y, ε * ε - ε = (V.l : O) * y)
    (hεx : ∀ x : O, (∀ a, V.MM (em a x)) → ∃ y, ε * x = (V.l : O) * y)
    (M : ℕ → O) (hM : ∀ (N : ℕ) a, V.Ge ((N + 1 : ℕ) : ℝ) (em a (M (N + 1) - M N))) :
    ∃ φ : Pt C 1 dd, (∀ i, IntS V (φ i)) ∧ (∀ i, MvPowerSeries.constantCoeff (φ i) = 0) ∧
      comp1 φ (addOf Y.B.G.F (pt C (n := 2) dd 0) (pt C (n := 2) dd 1)) =
        addOf Y.B.G.F (comp1 φ (pt C (n := 2) dd 0)) (comp1 φ (pt C (n := 2) dd 1)) ∧
      ∀ i, TendsS V (fun n => Y.B.A.act (M n * ε ^ V.l ^ n) i) (φ i) := by
  have cvA := actCv_of Y em ε hε (fun a => hemI a ε) hεx M hM
  have hεsx : ∀ x : O, (∀ a, V.MM (em a x)) → ∃ y, star ε * x = (V.l : O) * y := by
    intro x hx
    obtain ⟨y, hy⟩ := hεx (star x) fun a => by rw [hconj]; exact hx (a + sh)
    refine ⟨star y, ?_⟩
    have h := congrArg star hy
    simp only [star_mul, star_star, star_natCast] at h
    rw [mul_comm, h, mul_comm]
  have hMs : ∀ (N : ℕ) a, V.Ge ((N + 1 : ℕ) : ℝ) (em a (star (M (N + 1)) - star (M N))) := fun N a => by
    rw [← star_sub, hconj]; exact hM N (a + sh)
  have cvB := actCv_of Y em (star ε) (star_rel hε) (fun a => hemI a _) hεsx (fun N => star (M N)) hMs
  have sA : (fun n => star (M n * ε ^ V.l ^ n)) = fun n => star (M n) * star ε ^ V.l ^ n :=
    funext fun n => by rw [star_mul', star_pow]
  obtain ⟨φ, -, hφI, -, hφlim, -, hhom, -⟩ := endomorphism_limit_integral Y (fun n => M n * ε ^ V.l ^ n) cvA (by rw [sA]; exact cvB)
  have hT : ∀ i, TendsS V (fun n => Y.B.A.act (M n * ε ^ V.l ^ n) i) (φ i) := tends_of_endomorphism_limit Y hφlim
  exact ⟨φ, hφI, const_of_lim Y hT, hhom, hT⟩
end Formalism.L2.FormalSeriesBounds.StartSelf
