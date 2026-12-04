-- Prove2me | solution 1 for GlobalTheory.PairScheme.formallyUnramified_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:28:56.063483+00:00
-- url     : https://prove2.me/submissions/f607717f-17c8-403b-914d-40feb53934d1

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ed.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPullbackPow
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueIota
import Definitions.hex_11.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FormallyUnramifiedMulInvertibleInteger
import Definitions.hex_b8.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionPairRepresentative
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_20.hex_57.Thm_GlobalTheory_formallyUnramified_mulA
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory GlobalTheory.PairScheme
open GlobalTheory.TorusModel GlobalTheory.TorsionFormCompare
namespace GlobalTheory.PairScheme
theorem _root_.solution {S S' N W : Scheme.{0}} (G : Over S) [GrpObj G] [IsCommMonObj G] (k : ℕ)
    (j : S' ⟶ S) (hk : IsUnit (k : Γ(S', ⊤))) (w : W ⟶ S) [IsOpenImmersion w] {s : W ⟶ G.left} (hs : s ≫ G.hom = w)
    {n : N ⟶ G.left} {q : N ⟶ W} (H : IsPullback n q ((𝟙 G) ^ k : G ⟶ G).left s) :
    FormallyUnramified (pullback.snd (q ≫ w) j) := by
  have hm : ((𝟙 G) ^ k : G ⟶ G).left ≫ G.hom = G.hom := Over.w _
  have hn : n ≫ G.hom = q ≫ w := by rw [← hm, ← Category.assoc, H.w, Category.assoc, hs]
  have e : (Over.pullback j).map ((𝟙 G) ^ k : G ⟶ G) = mulA ((Over.pullback j).obj G) k :=
    (map_pow (Over.pullback j).homMonoidHom (𝟙 G) k).trans
      (congrArg (· ^ k) (CategoryTheory.Functor.map_id (Over.pullback j) G))
  let m' : pullback G.hom j ⟶ pullback G.hom j := ((Over.pullback j).map ((𝟙 G) ^ k : G ⟶ G)).left
  have hu : FormallyUnramified m' := by
    have := formallyUnramified_mulA S' ((Over.pullback j).obj G) k hk
    rw [← e] at this
    exact this
  have m1 : m' ≫ pullback.fst G.hom j = pullback.fst G.hom j ≫ ((𝟙 G) ^ k : G ⟶ G).left := pullback.lift_fst _ _ _
  have m2 : m' ≫ pullback.snd G.hom j = pullback.snd G.hom j := pullback.lift_snd _ _ _
  have PR : IsPullback (pullback.fst G.hom j) m' ((𝟙 G) ^ k : G ⟶ G).left (pullback.fst G.hom j) :=
    IsPullback.of_bot (by rw [m2, hm]; exact IsPullback.of_hasPullback _ _) m1.symm (IsPullback.of_hasPullback _ _)
  let q' : pullback (q ≫ w) j ⟶ pullback w j :=
    pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])
  have q1 : q' ≫ pullback.fst w j = pullback.fst _ _ ≫ q := pullback.lift_fst _ _ _
  have q2 : q' ≫ pullback.snd w j = pullback.snd _ _ := pullback.lift_snd _ _ _
  have PQ : IsPullback (pullback.fst (q ≫ w) j) q' q (pullback.fst w j) :=
    IsPullback.of_bot (by rw [q2]; exact IsPullback.of_hasPullback _ _) q1.symm (IsPullback.of_hasPullback _ _)
  let n' : pullback (q ≫ w) j ⟶ pullback G.hom j :=
    pullback.lift (pullback.fst _ _ ≫ n) (pullback.snd _ _) (by rw [Category.assoc, hn, pullback.condition])
  have n1 : n' ≫ pullback.fst G.hom j = pullback.fst _ _ ≫ n := pullback.lift_fst _ _ _
  have n2 : n' ≫ pullback.snd G.hom j = pullback.snd _ _ := pullback.lift_snd _ _ _
  let s' : pullback w j ⟶ pullback G.hom j :=
    pullback.lift (pullback.fst _ _ ≫ s) (pullback.snd _ _) (by rw [Category.assoc, hs, pullback.condition])
  have s1 : s' ≫ pullback.fst G.hom j = pullback.fst _ _ ≫ s := pullback.lift_fst _ _ _
  have s2 : s' ≫ pullback.snd G.hom j = pullback.snd _ _ := pullback.lift_snd _ _ _
  have PL : IsPullback n' q' m' s' := by
    refine IsPullback.of_right (by rw [n1, s1]; exact PQ.paste_horiz H) ?_ PR
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, m1, s1, reassoc_of% n1, reassoc_of% q1, H.w]
    · rw [Category.assoc, Category.assoc, m2, s2, n2, q2]
  have : FormallyUnramified q' := MorphismProperty.of_isPullback (P := @FormallyUnramified) PL hu
  rw [← q2]
  exact MorphismProperty.comp_mem (@FormallyUnramified) _ _ this inferInstance
end GlobalTheory.PairScheme
