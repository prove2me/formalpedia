-- Prove2me | solution 1 for Formalism.L2.Col.GSDBC.splitOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:01:56.766555+00:00
-- url     : https://prove2.me/submissions/38ed0f5a-5c2d-4e70-beff-2918156d16cd

import Mathlib
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
import Theorems.hex_84.hex_2e.Thm_Formalism_L2_Col_HeckePolyFor_of_dvd
import Theorems.hex_6a.hex_76.Thm_Formalism_L2_Col_GSDBC_Lifts_sub
import Theorems.hex_e4.hex_f8.Thm_Formalism_L2_Col_GSDBC_Lifts_mul
import Theorems.hex_5f.hex_03.Thm_Formalism_L2_Col_GSDBC_Lifts_sum
import Theorems.hex_f5.hex_9e.Thm_Formalism_L2_Col_GSDBC_Lifts_aeval
import Theorems.hex_36.hex_46.Thm_Formalism_L2_Col_GSDBC_Lifts_eq_zero
import Theorems.hex_ad.hex_f0.Thm_Formalism_L2_Col_GSDBC_finiteDimensional
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_1d.hex_69.Thm_Formalism_L2_Col_hfs_iSup_maxGen_of_splits
import Theorems.hex_78.hex_3e.Thm_Formalism_L2_Col_hfs_iSup_maxGen_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] {ι : K →+* L}
  {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
open Formalism.L2.Col.GSDBC
variable {b}
variable (b)
namespace Formalism.L2.Col.GSDBC
theorem _root_.solution (F : CoefFrame ι) [FiniteDimensional K S.EqFun] {I : Type} (op : I → Module.End K S.EqFun)
    (op' : I → Module.End L S'.EqFun) (hl : ∀ x, b.Lifts (op' x) (op x)) (hc : PairComm op) {p : K[X]}
    (hp : HeckePolyFor op p) (hsp : (p.map ι).Splits) : SplitOver op' := by
  haveI := b.finiteDimensional F
  obtain ⟨hp0, s, hs, hd⟩ := hp
  have hcomm : ∀ y z, Commute (op' y) (op' z) := fun y z => by
    have h0 : b.Lifts (op' y * op' z - op' z * op' y) 0 := by
      have := ((hl y).mul (hl z)).sub ((hl z).mul (hl y))
      rwa [(hc y z).eq, sub_self] at this
    exact sub_eq_zero.mp (Lifts.eq_zero b F h0)
  have hsplit : ∀ y ∈ s, ⨆ μ, (op' y).maxGenEigenspace μ = ⊤ := by
    intro y hy
    apply hfs_iSup_maxGen_of_splits
    have h0 : b.Lifts (Polynomial.aeval (op' y) (p.map ι)) 0 := by
      have := (hl y).aeval p
      rwa [hd y hy] at this
    have hann : Polynomial.aeval (op' y) (p.map ι) = 0 := Lifts.eq_zero b F h0
    exact hsp.of_dvd (Polynomial.map_ne_zero hp0) (minpoly.dvd L _ hann)
  intro x
  obtain ⟨c, hcx⟩ := hs x
  have h0 : b.Lifts (op' x - ∑ y ∈ s, ι (c y) • op' y) 0 := by
    have := (hl x).sub (Lifts.sum (b := b) s c fun y _ => hl y)
    rwa [← hcx, sub_self] at this
  have hx : op' x = ∑ y ∈ s, ι (c y) • op' y := sub_eq_zero.mp (Lifts.eq_zero b F h0)
  rw [hx]
  exact hfs_iSup_maxGen_sum s op' (fun y => ι (c y)) (fun y _ z _ => hcomm y z) hsplit
end Formalism.L2.Col.GSDBC
