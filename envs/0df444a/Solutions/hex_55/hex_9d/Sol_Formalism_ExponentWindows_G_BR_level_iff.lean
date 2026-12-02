-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.level_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:44:50.805767+00:00
-- url     : https://prove2.me/submissions/7be0a384-8adc-4759-862d-fe1af86608bd

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_f6.hex_3f.Thm_Formalism_ExponentWindows_G_BR_core_mp
import Theorems.hex_a8.hex_98.Thm_Formalism_ExponentWindows_G_BR_core_mpr
import Theorems.hex_e2.hex_2e.Thm_Formalism_ExponentWindows_G_BR_nb_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {B : E.Base O}
  {n : ℕ} {V : Type} [AddCommGroup V] [Module (PowerSeries O) V] {L : E.Lat B n V} {c : ZMod n}
  {ell : ℕ} {H : ℕ → ℕ} {r : ℕ} {S : E.LevelData L c ell (abelian₂ B.p H ell) r} {LL : Type} [Field LL]
  [Algebra O LL] {Ks : ℕ → Type} [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] {Δ D : Type}
  [AddCommGroup D] [Module LL D] {R : LevelModel S LL Ks Δ D} {η : ℕ} {kind : ℕ → Kind}
  {b : ℕ → ℕ} {lam : Fin r → D} {U : ℕ → Submodule O (Fin r → O)}
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (hϖ : Irreducible ϖ) (h : BridgeItems R ϖ η kind b lam U) {s : ℕ} (hs : s < ell)
    (y : Fin r → PowerSeries O) :
    S.locL s y ∈ S.Nb s ↔ LevelCond ϖ (B.p s) (H s) (b s) (kind s) (U s) y := by
  have := h.frac
  obtain ⟨ε, hε⟩ := h.k1b s hs
  have core : ∀ m m' : ℕ, m ≤ m' →
      (FA LL lam (R.ρ s) y ∈ Xi (Ks s) (St m m' (UOf (kind s) (b s) η (R.Fil s))) ↔
        ∃ (N : ℕ) (c z : Fin r → PowerSeries O), c ∈ ext (U s) ∧
          PowerSeries.C (ϖ ^ N) • y = B.p s ^ m • c + B.p s ^ m' • z) := fun m m' hm =>
    ⟨core_mp hϖ h.lamInd h.lamSpan (h.uIs s hs) (R.ρ_C s) (h.compl s hs) m m' y,
      core_mpr hϖ (h.uIs s hs) (R.ρ_C s) ε hε m m' hm y⟩
  cases hk : kind s with
  | thin =>
    rw [nb_iff h hs y (H s) (H s) (fun i hi => by
      simp only [hk, NbK, NbThin, St]
      split_ifs <;> first | rfl | omega), core _ _ le_rfl]
    constructor
    · rintro ⟨N, c, z, -, he⟩
      exact ⟨N, c + z, by rw [he, smul_add]⟩
    · rintro ⟨N, z, he⟩
      exact ⟨N, 0, z, Submodule.zero_mem _, by rw [he, smul_zero, zero_add]⟩
  | up =>
    rw [nb_iff h hs y (H s - b s) (H s) (fun i hi => by
      simp only [hk, NbK, NbUp, St]
      split_ifs <;> first | rfl | omega), core _ _ (Nat.sub_le _ _)]
    rfl
  | down =>
    rw [nb_iff h hs y (H s) (H s + b s) (fun i hi => by
      simp only [hk, NbK, NbDown, St]
      split_ifs <;> first | rfl | omega), core _ _ (Nat.le_add_right _ _)]
    rfl
end Formalism.ExponentWindows.G.BR
