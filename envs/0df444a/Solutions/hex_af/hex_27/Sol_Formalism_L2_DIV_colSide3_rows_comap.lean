-- Prove2me | solution 1 for Formalism.L2.DIV.colSide3_rows_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:20:52.07694+00:00
-- url     : https://prove2.me/submissions/a8a6de89-972a-4d11-881b-f5911d2f3591

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
variable (v0 : InfinitePlace X.K) {TU TC : Finset (Tup X.F X.E X.K S)} (h : TU ⊆ TC)
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
  (trIv : Fin R.m → (Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) → Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K)
variable (Zs : DefSub (colFam3 W Ch sel hX v0 TC Xg S0 xiVal trIv).amb3)
namespace Formalism.L2.DIV
theorem _root_.solution (P : Col.LevFam X.E X.K R.r Pr.vGs) (t : TupF TU) :
    (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).nV t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).nV (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).HV t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).HV (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).Mt t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).Mt (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).dQ t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).dQ (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).Pq t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).Pq (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).XQ t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).XQ (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).Qp t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).Qp (TupF.incl h t) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Formalism.L2.DIV
