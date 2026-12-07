-- Prove2me | solution 1 for GlobalTheory.LiftSpan.psi_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:36.244332+00:00
-- url     : https://prove2.me/submissions/de551316-3f39-4343-b2a6-22b682015404

import Mathlib
import Definitions.hex_6d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapOfOfPtIdent
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_e4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsIndependentAndSpan
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsSpanOfClassSumsSpan
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.LiftSpan
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.OneMapTuples GlobalTheory.OneMapAll GlobalTheory.FieldBC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {i : Fin D.R.m}
  {κ : WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : (R.MW i (sg0 D A)).Vec}
  {ι : (T.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)}
  {x₀ : (D.host.E →+* ℂ) → Matrix (Fin D.R.r) (Fin D.R.r) ℂ}
namespace GlobalTheory.LiftSpan
theorem _root_.solution {Tp : Type} {tup : Tp → T0} (O : OMDat T.toCore R i Tp tup) (hV : T.V ((i : ℕ) + 1) T.σ₀ = Wc D i)
    {cc : (T.U ((i : ℕ) + 1) O.s0).Comp → ℂ} (hcc : ∀ k, cc k ≠ 0) {I : Type} [Fintype I] (a : I → ℂ)
    (f : I → T.R ((i : ℕ) + 1)) (g : GA D (Wc D i)) (h : ∑ l, a l * O.phi cc (f l) g = 0) :
    ∑ l, a l * psi T ((i : ℕ) + 1) hV (f l) g = 0 := by
  have e1 : ∀ l, cc (O.dict g).1 * psi T ((i : ℕ) + 1) hV (f l) g =
      T.cE ((i : ℕ) + 1) O.s0 (O.dict g).1 * O.phi cc (f l) g := fun l => by
    show cc (O.dict g).1 * (T.cE ((i : ℕ) + 1) O.s0 (O.dict g).1 * O.mu g *
        rdU (T.U ((i : ℕ) + 1) O.s0) (f l) (O.dict g).1 (O.dict g).2) =
      T.cE ((i : ℕ) + 1) O.s0 (O.dict g).1 * (cc (O.dict g).1 * O.mu g *
        rdU (T.U ((i : ℕ) + 1) O.s0) (f l) (O.dict g).1 (O.dict g).2)
    ring
  refine mul_left_cancel₀ (hcc (O.dict g).1) ?_
  rw [mul_zero, Finset.mul_sum, ← mul_zero (T.cE ((i : ℕ) + 1) O.s0 (O.dict g).1), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_left_comm, e1 l, mul_left_comm]
end GlobalTheory.LiftSpan
