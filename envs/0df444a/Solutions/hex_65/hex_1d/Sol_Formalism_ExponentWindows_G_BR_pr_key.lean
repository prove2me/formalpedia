-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.pr_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:19.25411+00:00
-- url     : https://prove2.me/submissions/9a1c5228-dccf-4343-bfb0-837122235de2

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_c9.hex_3b.Thm_Formalism_ExponentWindows_G_BR_Fy_const
import Theorems.hex_f7.hex_3d.Thm_Formalism_ExponentWindows_G_BR_FA_cst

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
omit [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (h : BridgeItems R ϖ η kind b lam U) {s : ℕ} (hs : s < ell)
    (y : Fin r → PowerSeries O) (N : ℕ) (o : Fin r → O) (d : D) (e : S.Lv)
    (hd : algebraMap O LL (ϖ ^ N) • d = ∑ k, algebraMap O LL (o k) • lam k)
    (he : R.pr s e = cstD (Ks s) d) :
    R.pr s (S.locL s (PowerSeries.C (ϖ ^ N) • y - abelian₂ B.p H ell • cst o)) =
      R.pr s (PowerSeries.C (ϖ ^ N) • (S.locL s y - e)) := by
  have h1 : R.pr s (abelian₂ B.p H ell • S.locL s (cst o)) = R.pr s (PowerSeries.C (ϖ ^ N) • e) := by
    have h2 : R.pr s (abelian₂ B.p H ell • S.locL s (cst o)) = FA LL lam (R.ρ s) (cst o) :=
      h.locLIs s hs (cst o)
    rw [h2, FA_cst lam (R.ρ s) (R.ρ_C s), ← hd, R.pr_smul, he, R.ρ_C]
    have h3 := Fy_const (Ks := Ks s) (fun _ : Fin 1 => d) (fun _ => algebraMap O LL (ϖ ^ N))
    simp only [Fy, Finset.univ_unique, Finset.sum_singleton] at h3
    exact h3.symm
  rw [map_sub, map_smul, map_smul, map_sub, smul_sub, map_sub, h1]
end Formalism.ExponentWindows.G.BR
