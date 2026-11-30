-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumSeqPf.LeafKumSeq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:38:21.65514+00:00
-- url     : https://prove2.me/submissions/b888bca7-5edf-4e77-9a3a-46168bcf3902

import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut
import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Theorems.hex_86.hex_92.Thm_LateralTheory_E_H2CurveOrder_LeafKumSeqPf_kumSC_shortExact
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumSeqPf
namespace LateralTheory.E.H2CurveOrder.LeafKumSeqPf
theorem _root_.solution (hM : LeafKumMu) (hH : KummerUnitsSurjectH0) : LateralTheory.E.LeafKumCut.LeafKumSeq := by
  intro hy q _ B _ hq
  have hA7 : A7 := hy.2.2.2.2.2.1
  obtain ⟨z, hz⟩ := hA7 ℤ (kumSC q) (kumSC_shortExact q)
  obtain ⟨h1, h2, h3⟩ := hz ((chains ℤ).obj (sp B)) 0
  obtain ⟨e1⟩ := hM hy q B hq
  obtain ⟨c, hcs, hcq⟩ := hH hy q B hq
  let δ : H ℤ (sp B) (kumSC q).X₃ 0 →+ H ℤ (sp B) (kernel (powGm q)) 1 :=
    HK.ext ℤ ((chains ℤ).obj (sp B)) z 0 (0 + 1) rfl
  have h2 : Function.Exact (HK.post ℤ ((chains ℤ).obj (sp B)) (kumSC q).g 0) δ := h2
  have h3 : Function.Exact δ (HK.post ℤ ((chains ℤ).obj (sp B)) (kumSC q).f 1) := h3
  let g : Additive Bˣ →+ Ht q (sp B) 1 1 := e1.toAddMonoidHom.comp (δ.comp c)
  let φ : Bˣ →* Multiplicative (Ht q (sp B) 1 1) :=
    { toFun := fun u => Multiplicative.ofAdd (g (Additive.ofMul u))
      map_one' := by simp
      map_mul' := fun x y => by simp only [ofMul_mul, map_add, ofAdd_add] }
  have hφ : (powMonoidHom q : Bˣ →* Bˣ).range ≤ φ.ker := by
    rintro _ ⟨u, rfl⟩
    rw [MonoidHom.mem_ker]
    have hz0 : δ (c (q • Additive.ofMul u)) = 0 := (h2 _).mpr (hcq _)
    show Multiplicative.ofAdd (e1 (δ (c (Additive.ofMul (u ^ q))))) = 1
    rw [ofMul_pow, hz0, map_zero]
    rfl
  let ψ := QuotientGroup.lift _ φ hφ
  let a : Additive (Bˣ ⧸ (powMonoidHom q : Bˣ →* Bˣ).range) →+ Ht q (sp B) 1 1 :=
    { toFun := fun x => Multiplicative.toAdd (ψ (Additive.toMul x))
      map_zero' := by simp
      map_add' := fun x y => by simp only [toMul_add, map_mul, toAdd_mul] }
  refine ⟨a,
    (HK.post ℤ ((chains ℤ).obj (sp B)) (kumSC q).f 1).comp e1.symm.toAddMonoidHom, ?_⟩
  intro y
  constructor
  · intro hb
    obtain ⟨w, hw⟩ := (h3 (e1.symm y)).mp hb
    obtain ⟨v, rfl⟩ := hcs w
    refine ⟨Additive.ofMul (QuotientGroup.mk (Additive.toMul v)), ?_⟩
    show e1 (δ (c (Additive.ofMul (Additive.toMul v)))) = y
    rw [ofMul_toMul]
    rw [hw]; simp
  · rintro ⟨x, rfl⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    have hx : x = Additive.ofMul (QuotientGroup.mk u) := by rw [hu]; rfl
    subst hx
    show HK.post ℤ _ (kumSC q).f 1 (e1.symm (e1 (δ (c (Additive.ofMul u))))) = 0
    rw [AddEquiv.symm_apply_apply]
    exact (h3 _).mpr ⟨_, rfl⟩
end LateralTheory.E.H2CurveOrder.LeafKumSeqPf
