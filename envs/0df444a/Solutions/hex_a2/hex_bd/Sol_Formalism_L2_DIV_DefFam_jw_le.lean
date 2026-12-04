-- Prove2me | solution 1 for Formalism.L2.DIV.DefFam.jw_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:54:47.16709+00:00
-- url     : https://prove2.me/submissions/2a1f78a3-689d-4f24-af8e-67d2df59add1

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_c8.hex_13.Thm_Formalism_L2_DIV_local_bounds_from_exponent
import Theorems.hex_98.hex_8e.Thm_Formalism_L2_DIV_DefFam_blockHyp_lift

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
open Formalism.DivisionValues Formalism.L2.Indef
open CyclotomicLifting
open CyclotomicLifting
open Formalism.L2.DIV.DefFam
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T J : Type} [Fintype J] (F : DefFam K G Pl0 T J)
namespace Formalism.L2.DIV.DefFam
theorem _root_.solution {s : ℕ} (h : F.Ok s) (P : Subgroup G) (ψ : P →* Kˣ) (Zs : DefSub F.amb) (j : J) (t : T)
    (w : HeightOneSpectrum (𝓞 K)) :
    jw ((F.side P ψ Zs).HT j t) w ((F.side P ψ Zs).Tl j t) ≤
      (F.etaJW P ψ Zs j t w : ℤ) + ((F.side P ψ Zs).dZ j t : ℤ) *
        ((F.JJW P ψ Zs j t w : ℤ) + vw w (((F.L j t).DG (F.lvlA P ψ) : ℕ) : K) + vw w (s : K)) :=
  local_bounds_from_exponent K G Pl0 (F.L j t) (F.lvlA P ψ) (Zs.Zl j t) F.v0 s (F.blockHyp_lift h P ψ j t) w
end Formalism.L2.DIV.DefFam
