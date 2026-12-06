-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.rowTieSelf_std
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:14:48.628558+00:00
-- url     : https://prove2.me/submissions/97cd9448-2372-4b11-a5dc-d115159e05e5

import Definitions.hex_53.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMainS
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFlagS
import Theorems.hex_2f.hex_9e.Thm_Formalism_L2_FormalSeriesBounds_rowTieSelf_main
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds Formalism.L2.Pj NumberField Formalism.L2.FormalSeriesBounds.RF
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
section Flag
variable {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d] {m : ZMod d → ℕ} {J : Fin 2 → Type} [∀ g, Fintype (J g)]
end Flag
end Formalism.L2.FormalSeriesBounds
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
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds Formalism.L2.Pj NumberField Formalism.L2.FormalSeriesBounds.RF
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {C : Type} [Field C] [CharZero C] {V : VF C}
variable {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} {Orb : Type} [Fintype Orb]
theorem solution (G : GeoInS Xo c) (hstar : ∀ a : 𝓞 E, star a = H.bar a)
    {C3 : IntChart T io y} {ι : T.Fr →+* C} (hι : EmbOK T V ι)
    (hd : ¬ ((V.l : ℤ) ∣ Algebra.discr ℤ (Module.Free.chooseBasis ℤ (𝓞 E)))) {k : ℕ}
    {Y : FBChart C V (𝓞 E) (chD C3.ch)} (hY : IsBC C3 ι k Y) {lab : LabS E C Orb 2}
    (ha : LabSArith V io ι lab) (hr : lab.RankOK Dw) :
    ∃ (X : ∀ o, RowData C V 2 (fun _ => lab.II Dw o) (JJ fun _ => lab.II Dw o)) (F : ∀ o, Flag (X o)),
      (∀ o, (X o).n = lab.n ∧ (X o).m = lab.j + lab.j' ∧ (X o).rh = 0 ∧ (∀ g b, (X o).big g b ↔ lab.big o g b) ∧
        ∀ g t, (X o).rkF g t = Dw.mult (lab.tau o (idxS lab.hd g t))) ∧
      ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (ν : ℝ), (ν : EReal) ≤ nuLocC C3 (eOf T V) k a n →
        ∀ (N : ℕ) (_ : Fin N × Fin 2 ↪ Fin n) (nW : ℕ), nW ≤ 2 * N + 1 →
        ∀ gaC : Orb → ZMod 2 → ℕ → ℕ,
        (∀ o, (X o).Alt) → lab.j' < lab.n → (∀ o s q, gaC o s q ≠ 0 → 1 ≤ q ∧ q ≤ (X o).rkF 0 s) →
        WtTieC Dw.mult lab.tau gaC (fun τ i => a (τ, i)) →
        ValBlocksC X F nW gaC ν := by
  obtain ⟨X, hX, hV⟩ := rowTieSelf_main G hstar hι hd hY ha hr
  refine ⟨X, fun o => stdFlagS lab.hd (X o) (hX o).2.2.2.2, fun o => ⟨(hX o).1, (hX o).2.1, (hX o).2.2.1, (hX o).2.2.2.1,
    fun g t => rkF_sigmaS lab.hd (X o) (hX o).2.2.2.2 g t⟩, ?_⟩
  intro a n ν hν N pl nW hn gaC hA hj supp tie
  exact hV a n ν hν N pl _ nW hn gaC (fun _ _ _ _ => rfl) hA hj supp tie
