-- Prove2me | solution 1 for GlobalTheory.CM.ExSt.hypotheses_of_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:11:29.441611+00:00
-- url     : https://prove2.me/submissions/d524d4e9-7cd5-4b9e-9580-659aaab5f18c

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Theorems.hex_f9.hex_e4.Thm_GlobalTheory_PeriodNonempty_exists_isPeriod
import Theorems.hex_80.hex_57.Thm_GlobalTheory_PureTypeModel_exists_isTypeFn
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM
open GlobalTheory.CM.ExSt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.ExSt
theorem _root_.solution (h₁ : N1ab) (h₂ : N1c) (D : Datum H) (hp : D.p = 1) (hq : D.q = 0) (l : Level H) :
    ∃ (Xo : Moduli D l) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n)
      (Pe : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty Pe) (Z : CMLat hP D.p D.q),
      Nontrivial (FU.Di i).La ∧ ∀ j, Function.Injective (Z.f j) ∧ Z.hh j = 1 := by
  obtain ⟨Xo⟩ := h₁ E H D l (by omega)
  obtain ⟨g, ty, hty⟩ := PureTypeModel.exists_isTypeFn H D.p D.q
  obtain ⟨FU⟩ := h₂ E H D l Xo (algebraMap (KA l) ℂ) g ty (by omega) rfl hty
  let i : Fin FU.n := ⟨0, FU.n_pos⟩
  obtain ⟨a, b⟩ := FU.sig i
  obtain ⟨Pe, hP⟩ := PeriodNonempty.exists_isPeriod E H (FU.Di i) g ty (by rw [a, b]; exact hty)
  have key : ∀ p q : ℕ, p = 1 → q = 0 → IsTypeFn H p q ty →
      ∃ Z : CMLat hP p q, ∀ j, Function.Injective (Z.f j) ∧ Z.hh j = 1 := by
    rintro _ _ rfl rfl hty
    refine ⟨LatModel.selfLat (a.trans hp) (b.trans hq) hP hty, fun j => ?_⟩
    rcases j with j | j
    · exact ⟨fun _ _ h => h, rfl⟩
    · exact j.elim0
  obtain ⟨Z, hZ⟩ := key _ _ hp hq hty
  refine ⟨Xo, g, ty, FU, i, Pe, hP, Z, ?_, hZ⟩
  refine Module.nontrivial_of_finrank_pos (R := 𝓞 E) ?_
  rw [(FU.Di i).rank, a, hp]
  omega
end GlobalTheory.CM.ExSt
