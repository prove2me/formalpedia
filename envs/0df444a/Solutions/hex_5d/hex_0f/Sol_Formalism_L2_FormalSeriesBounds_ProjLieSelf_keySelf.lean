-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ProjLieSelf.keySelf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:45:09.209597+00:00
-- url     : https://prove2.me/submissions/5eacfb74-a079-43aa-9ef9-5890e1c3d597

import Definitions.hex_76.hex_eb.Def_Formalism_LocalToGlobal_CharacterGerms_ProjFBOfEig
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Definitions.hex_ba.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjLieSelf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0a.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyRes_keyRes_holds
import Theorems.hex_74.hex_e9.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_keyDelta_holds
import Theorems.hex_59.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_keyLA_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ProjLieSelf
open PartialDerivEval RowTiePE0 RowTiePProj RowTiePLSmall RowTiePLie RowTiePSplit RowTiePKey
namespace Formalism.L2.FormalSeriesBounds.ProjLieSelf
theorem _root_.solution (hE : KeyEigSt) {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O]
    {dd : ℕ} (Y : FBChart C V O dd) {d : ℕ} [NeZero d] {I0 : Type} [Fintype I0] (p : SelfData Y d I0) (ε : O)
    (hε : ∃ y, ε * ε - ε = (V.l : O) * y) (hε1 : ∀ a, V.MM (p.em a ε - 1))
    (hεx : ∀ x : O, (∀ a, V.MM (p.em a x)) → ∃ y, ε * x = (V.l : O) * y) (e : Pt C 1 dd)
    (he : ∀ (N : ℕ) i μ, ∃ n0 : ℕ, ∀ n ≥ n0,
      V.Ge N (MvPowerSeries.coeff μ (e i) - MvPowerSeries.coeff μ (Y.B.A.act (ε ^ V.l ^ n) i))) (x : O) :
    Polynomial.aeval (linM (Y.B.A.act x)) (∏ c : ZMod d, (Polynomial.X - Polynomial.C (p.em c x))) * linM e = 0 := by
  let K : KeyData C V O dd d :=
    { ρ := linHom Y
      ρ_int := fun x i j => Y.intAct x i _
      P := linM e
      em := p.em
      em_int := p.em_int
      em_frob := p.em_frob
      ε := ε
      ε_idem := hε
      ε_one := hε1
      ε_ann := hεx
      P_lim := fun N i j => he N i _ }
  exact keyLA_of hE RowTiePKeyRes.keyRes_holds keyDelta_holds C V Y.algClosed Y.cpl O dd d K x
end Formalism.L2.FormalSeriesBounds.ProjLieSelf
