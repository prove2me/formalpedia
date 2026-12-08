-- Prove2me | solution 1 for GlobalTheory.LocMod.Witness.lat_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:00:56.313798+00:00
-- url     : https://prove2.me/submissions/0acdb1fe-cac6-43e5-a41c-2a4c5be410c1

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContrFactor
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_9b.hex_39.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ReflectionBoostMatrixConjTransposeMulSelf
import Definitions.hex_f3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearOfBilinearSchwartzBruhatProduct
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Theorems.hex_ab.hex_3b.Thm_GlobalTheory_LocMod_Witness_up_half
import Theorems.hex_c5.hex_83.Thm_GlobalTheory_LocMod_Witness_up_cont
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_f7.hex_be.Thm_GlobalTheory_Doubling_adele_ext
import Theorems.hex_6e.hex_c8.Thm_GlobalTheory_LatOpen_isOpen_nsmul_latO
import Theorems.hex_d3.hex_19.Thm_GlobalTheory_SplitScalar_adele_ext
import Theorems.hex_7f.hex_a2.Thm_GlobalTheory_SplitScalar_half_fin
import Theorems.hex_0f.hex_9d.Thm_GlobalTheory_SplitScalar_latO_fin
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
open GlobalTheory.LocMod.Witness
open GlobalTheory.SplitHalf
open scoped Topology
variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] {S T : HSp D}
  (FS : Frame k S.rank Y') (FT : Frame k T.rank Y)
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
include hS hT
namespace GlobalTheory.LocMod.Witness
theorem _root_.solution : IsOpen (((latO S T ΛS ΛT fun _ => True).comap (upH p FS FT) : AddSubgroup _) : Set (Matrix Y Y' k)) := by
  convert (GlobalTheory.LatOpen.isOpen_nsmul_latO D S T ΛS ΛT hS hT 1 one_pos).preimage (up_cont p FS FT) using 1
  ext x
  constructor
  · intro hx
    refine ⟨_, hx, ?_⟩
    change (p.up FS FT x - 1 • p.up FS FT x).map _ = 0
    rw [one_smul, sub_self]
    exact Matrix.map_zero _ (finPart D).map_zero
  · rintro ⟨l, hl, h⟩
    have : p.up FS FT x = l := by
      ext i j
      have h1 := congrFun (congrFun h i) j
      rw [one_smul] at h1
      have h2 := congrFun (congrFun (GlobalTheory.SplitScalar.latO_fin hl) i) j
      have h3 := congrFun (congrFun (GlobalTheory.SplitScalar.half_fin p.split (up_half p FS FT x)) i) j
      refine GlobalTheory.SplitScalar.adele_ext (h3.trans h2.symm) (sub_eq_zero.1 ?_)
      rw [← RingHom.map_sub]
      exact h1
    change p.up FS FT x ∈ (latO S T ΛS ΛT fun _ => True)
    rwa [this]
end GlobalTheory.LocMod.Witness
