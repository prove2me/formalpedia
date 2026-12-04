-- Prove2me | solution 1 for GlobalTheory.PhaseRationalDegenerate.levChi_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:14:32.783771+00:00
-- url     : https://prove2.me/submissions/73d13e3e-2a45-4eda-8c47-42fd91b4b29c

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_01.hex_f3.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OfBeforeProjector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.PhaseRationalDegenerate
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj
  ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.IndefR.FWT
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {C : Core D} [Algebra C.Q.c.F D.what₂.LL] {R : RealDat D A C.Q.c.F} {i : Fin D.R.m} {Tp : Type} {tup : Tp → T0}
  (O : OMDat C R i Tp tup) (κ : WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : (R.MW i (sg0 D A)).Vec)
  (cc : (C.U ((i : ℕ) + 1) O.s0).Comp → ℂ)
namespace GlobalTheory.PhaseRationalDegenerate
theorem _root_.solution (k : GA D (Wc D i)) :
    Formalism.IndefR.Lev.levChi (Wc D i) (R.βW i) (Formalism.IndefR.Lev.flagL (R.datWp i R.triv)) k = 1 := by
  unfold Formalism.IndefR.Lev.levChi levFn
  have h1 : ∀ x, ext1 (Formalism.IndefR.Lev.flagL (R.datWp i R.triv)).P.H (Formalism.IndefR.Lev.flagL (R.datWp i R.triv)).P.chi x = 1 := by
    intro x
    unfold ext1
    split_ifs <;> rfl
  rw [h1, one_mul, Finset.prod_eq_one, Finset.prod_eq_one, one_mul, Units.val_one]
  · intro PP hP; exact absurd hP (Finset.notMem_empty _)
  · intro PP _; exact Finset.prod_eq_one fun c hc => absurd hc (Finset.notMem_empty _)
end GlobalTheory.PhaseRationalDegenerate
