-- Prove2me | solution 1 for Formalism.L2.DIV.CyclotomicLifting.rat_of_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:48:29.712156+00:00
-- url     : https://prove2.me/submissions/14e4cf90-7158-4799-8e8a-b114545d8c8b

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
import Theorems.hex_95.hex_8f.Thm_Formalism_DivisionValues_ConjugateWeightGram_mem_cmMax_iff_twist
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_cb.Thm_Formalism_L2_DIV_emb_mulVec
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective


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
open Formalism.L2.DIV.CyclotomicLifting
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
namespace Formalism.L2.DIV.CyclotomicLifting
theorem _root_.solution {n d : ℕ} (E : Matrix (Fin n) (Fin d) K) (hE : Function.Injective E.mulVec)
    (hrat : ∀ i a, E i a ∈ cmMax K) (x : Fin d → K) (hz : ∀ i, E.mulVec x i ∈ cmMax K) (a : Fin d) :
    x a ∈ cmMax K := by
  rw [ConjugateWeightGram.mem_cmMax_iff_twist]
  intro σ
  have h1 : (E.map σ).mulVec (fun a => twist σ (x a)) = (E.map σ).mulVec (fun a => σ (x a)) := by
    have e1 : E.map (twist σ) = E.map σ := by
      ext i b
      exact (ConjugateWeightGram.mem_cmMax_iff_twist _).1 (hrat i b) σ
    rw [← e1, ← emb_mulVec (twist σ) E x, e1, ← emb_mulVec σ E x]
    funext i
    exact (ConjugateWeightGram.mem_cmMax_iff_twist _).1 (hz i) σ
  exact congrFun (map_injective_of_injective E hE σ h1) a
end Formalism.L2.DIV.CyclotomicLifting
