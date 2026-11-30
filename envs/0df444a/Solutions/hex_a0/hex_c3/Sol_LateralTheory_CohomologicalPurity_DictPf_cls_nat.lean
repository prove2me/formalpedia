-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.DictPf.cls_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:52:04.370688+00:00
-- url     : https://prove2.me/submissions/ae94893c-3d63-43bc-a67b-5d78c28dadeb

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Theorems.hex_76.hex_04.Thm_LateralTheory_CohomologicalPurity_DictPf_eD_n

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
variable (hD : Cl.LeafDisc) (hE : LeafEv) (hP : LeafPair) (hB : LeafDbl) (q : ℕ) (n i : ℤ)
include hD hE hP hB
namespace LateralTheory.CohomologicalPurity.DictPf
theorem _root_.solution {X' X : Scheme.{0}} (f : X' ⟶ X) (U' : X'.Opens) (U : X.Opens) (h : U' ≤ f ⁻¹ᵁ U)
    (a : Cl.Zc (KK q i) U n) (a' : Cl.Zc (KK q i) U' n) (ha : a'.1 = Sec.res f a.1) :
    Hs.pull q (opnMap f U' U h) n i (cls hD hE hP hB q n i U a) = cls hD hE hP hB q n i U' a' := by
  apply Subtype.ext
  show pull _ (dbl.map (opnMap f U' U h)) (tw q i) n (clsV hD hP hB q n i U a) = clsV hD hP hB q n i U' a'
  unfold clsV
  rw [← pull_comp]
  have e1 : dbl.map (opnMap f U' U h) ≫ (eD hB U).inv = (eD hB U').inv ≫ disc.map (Qmap f U' U h) := by
    rw [Iso.comp_inv_eq, Category.assoc, eD_n, Iso.inv_hom_id_assoc]
  rw [e1, pull_comp]
  erw [pull_cl hD q n i _ _ (Qmap f U' U h) _ (Mz_coc hE hP q n i a)]
  have il : pushout.inl _ _ ≫ Qmap f U' U h = yoneda.map f ≫ pushout.inl _ _ := pushout.inl_desc _ _ _
  have ir : pushout.inr _ _ ≫ Qmap f U' U h = yoneda.map f ≫ pushout.inr _ _ := pushout.inr_desc _ _ _
  have hm : (free _).map (Qmap f U' U h) ≫ Mz hP q n i U a = Mz hP q n i U' a' := by
    apply ext_ev hE hP
    · rw [← Category.assoc, ← Functor.map_comp, il, Functor.map_comp, Category.assoc, (hE _ _ _).2.2]
      unfold Mz; rw [mk_l, mk_l, ha]
    · rw [← Category.assoc, ← Functor.map_comp, ir, Functor.map_comp, Category.assoc, (hE _ _ _).2.2]
      unfold Mz; rw [mk_r, mk_r, sres_zero]
  rw [hm]
end LateralTheory.CohomologicalPurity.DictPf
