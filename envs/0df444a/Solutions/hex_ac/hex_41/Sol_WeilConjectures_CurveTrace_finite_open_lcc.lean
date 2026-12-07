-- Prove2me | solution 1 for WeilConjectures.CurveTrace.finite_open_lcc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:23.906079+00:00
-- url     : https://prove2.me/submissions/4bee53a3-9198-47a5-b46e-432007405949

import Mathlib
import Definitions.hex_82.hex_f3.Def_WeilConjectures_CurveTrace_LccTrivializationHeavy
import Definitions.hex_5c.hex_3d.Def_WeilConjectures_CurveTrace_PerfectOpenConstructibleBoundsHeavy2
import Definitions.hex_c9.hex_4e.Def_WeilConjectures_CurveTrace_PerfectOpenFiniteLccHeavy
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
import Definitions.hex_0e.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy2
import Definitions.hex_ac.hex_94.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy4

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.finite_open_lcc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X Z : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]

include c in

/-- Extension by zero of a finite locally constant sheaf from an open of a curve has finite cohomology -/
theorem _root_.solution (n : ℕ) (hn : (n : k) ≠ 0) :
    ∀ (L : SmallEtaleAbelianSheaf (openCompl i).toScheme), IsFiniteLocallyConstant L →
      n • 𝟙 L = 0 → ∀ q : ℕ, Finite (((shriek (jCompl i)).obj L).H q) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian c
  have : CompactSpace X := compactSpace_of_isProper c
  have : IsNoetherian X := ⟨⟩
  have : CompactSpace (openCompl i).toScheme :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have : IsNoetherian (openCompl i).toScheme := ⟨⟩
  classical
  by_cases hU : Nonempty (openCompl i).toScheme
  · have : IsIntegral (openCompl i).toScheme := isIntegral_of_isOpenImmersion (jCompl i)
    have step : ∀ m : ℕ,
        (∀ L : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsFiniteLocallyConstant L →
          n • 𝟙 L = 0 → Finite (((shriek (jCompl i)).obj L).H (m + 1))) →
        ∀ L : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsFiniteLocallyConstant L →
          n • 𝟙 L = 0 → Finite (((shriek (jCompl i)).obj L).H m) := by
      intro m ih L hL hnL
      let T := TrivializingCover.chooseOfLcc hL
      have : IsFinite T.π := T.finite
      have : AlgebraicGeometry.Etale T.π := T.etale
      have hP := finite_open_trace_middle c i T n hn hnL m
      have : Finite ((((traceSC T.π L).map (shriek (jCompl i))).X₂).H m) :=
        (hIso ((shriek (jCompl i)).mapIso ((smallEtalePushforward T.π).mapIso
          ((restrIsoPullback T.π).app L))) m).toEquiv.finite_iff.2 hP
      have : Finite ((((traceSC T.π L).map (shriek (jCompl i))).X₁).H (m + 1)) :=
        ih _ (lcc_kernel_trace T.π L hL) (nsmul_kernel_trace T.π L hnL)
      exact finite_H_third (shortExact_shriek_trace i T.surjective L) m
    have base : ∀ L : SmallEtaleAbelianSheaf (openCompl i).toScheme,
        IsFiniteLocallyConstant L → n • 𝟙 L = 0 →
        ∀ q : ℕ, 3 ≤ q → Finite (((shriek (jCompl i)).obj L).H q) := by
      intro L hL hnL q hq
      have := open_constructible_Hc_vanishing (openCompl i) c L
        (isConstructibleTorsion_of_isFiniteLocallyConstant hL) n hn hnL q (by omega)
      exact Finite.of_subsingleton
    have h2 := step 2 (fun L hL hnL => base L hL hnL 3 (by omega))
    have h1 := step 1 h2
    have h0 := step 0 h1
    intro L hL hnL q
    rcases q with _ | _ | _ | q
    · exact h0 L hL hnL
    · exact h1 L hL hnL
    · exact h2 L hL hnL
    · exact base L hL hnL (q + 3) (by omega)
  · intro L _ _ q
    have hEmpty : IsEmpty (openCompl i).toScheme := not_nonempty_iff.mp hU
    have hz : IsZero L := isZero_of_isZero_obj L fun W => by
      have : IsEmpty W.left := ⟨fun w => hEmpty.false (W.hom w)⟩
      exact isZero_obj_of_isEmpty L W
    have := subsingleton_H_of_isZero ((shriek (jCompl i)).map_isZero hz) q
    exact Finite.of_subsingleton

end WeilConjectures.CurveTrace
end

end
