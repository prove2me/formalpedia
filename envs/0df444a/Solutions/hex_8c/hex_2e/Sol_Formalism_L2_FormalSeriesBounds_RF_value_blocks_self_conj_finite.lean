-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RF.value_blocks_self_conj_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T07:57:45.9398+00:00
-- url     : https://prove2.me/submissions/a0611866-4a1c-4316-9799-3cc168a761be

import Definitions.hex_e1.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCHarm
import Definitions.hex_4e.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCFin
import Theorems.hex_58.hex_09.Thm_Formalism_L2_FormalSeriesBounds_RF_block_membership_self_conj_finite
import Theorems.hex_bf.hex_83.Thm_Formalism_L2_FormalSeriesBounds_RF_valBlocksC_chart
import Theorems.hex_a3.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_selfSep_ofLab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.RF
open Formalism.IncomingBounds Formalism.L2.Pj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {C : Type} [Field C] [CharZero C] {V : VF C}
variable {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} {Orb : Type} [Fintype Orb]
namespace Formalism.L2.FormalSeriesBounds.RF
theorem _root_.solution (hD : DescentSt Xo c) {C3 : IntChart T io y} {ι : T.Fr →+* C} (hι : EmbOK T V ι) {k : ℕ}
    {Y : FBChart C V (𝓞 E) (chD C3.ch)} (hY : IsBC C3 ι k Y) {lab : LabS E C Orb 2}
    (ha : LabSArith V io ι lab) (hg : LabSGeo C3 ι Y lab) (Hy : ∀ o, (Y.rawSelf (selfOfLab ha hg o)).Hyps V)
    (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hv : ValEqSelfSt Y (selfOfLab ha hg) Hy (chartLetterSystem C3 V ι a) n)
    (ν : ℝ) (hν : (ν : EReal) ≤ nuLocC C3 (eOf T V) k a n) {N : ℕ} (plc : Fin N × Fin 2 ↪ Fin n)
    (F : ∀ o, Flag (rdS Y (selfOfLab ha hg) Hy o)) (nW : ℕ) (hn : nW ≤ 2 * N + 1) (gaC : Orb → ZMod 2 → ℕ → ℕ)
    (std : ∀ o g t (q : Fin ((rdS Y (selfOfLab ha hg) Hy o).rkF g t)), ((F o).en g t q).2.val = q.val)
    (alt : ∀ o, (rdS Y (selfOfLab ha hg) Hy o).Alt) (hj : lab.j' < lab.n)
    (supp : ∀ o s k, gaC o s k ≠ 0 → 1 ≤ k ∧ k ≤ (rdS Y (selfOfLab ha hg) Hy o).rkF 0 s)
    (tie : WtTieC Dw.mult lab.tau gaC fun τ i => a (τ, i)) :
    ValBlocksC (fun o => rdS Y (selfOfLab ha hg) Hy o) F nW gaC ν :=
  valBlocksC_chart Y (selfOfLab ha hg) Hy (chartLetterSystem C3 V ι a) n ν (hν.trans (hD T io y C3 C V ι hι k Y hY a n))
    (selfSep_ofLab ha hg) hv plc F nW hn gaC (block_membership_self_conj_finite ha hg Hy a plc F gaC std alt hj supp tie) alt
    (fun _ => hj) (fun o s k h => (supp o s k h).2)
end Formalism.L2.FormalSeriesBounds.RF
