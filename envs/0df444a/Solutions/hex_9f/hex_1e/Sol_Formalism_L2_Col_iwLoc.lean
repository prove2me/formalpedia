-- Prove2me | solution 1 for Formalism.L2.Col.iwLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:37:40.900583+00:00
-- url     : https://prove2.me/submissions/b150d14b-6471-45ea-b53c-f3ef4c94041d

import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
import Definitions.hex_0c.hex_3e.Def_Formalism_LocalToGlobal_Columns_TiedGlRec
import Definitions.hex_b1.hex_15.Def_Formalism_LocalToGlobal_Columns_TiedHIw
import Theorems.hex_23.hex_5d.Thm_Formalism_L2_Col_hiw_levelVL_iff
import Theorems.hex_ae.hex_34.Thm_Formalism_L2_Col_inLevelZero_iff_unitriangular
import Theorems.hex_45.hex_a0.Thm_Formalism_L2_Col_hiw_closure
import Theorems.hex_ad.hex_21.Thm_Formalism_L2_Col_hiw_red
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_81.hex_4c.Thm_Formalism_L2_Col_colLevS_mem_iff
import Theorems.hex_b6.hex_46.Thm_Formalism_L2_Col_gco_mem_levLoc
import Theorems.hex_f2.hex_84.Thm_Formalism_L2_Col_gwOf_uniq
import Theorems.hex_8e.hex_17.Thm_Formalism_L2_Col_levLoc_le_levelVL
import Theorems.hex_78.hex_93.Thm_Formalism_L2_Col_mem_plUnder_iff_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
open Formalism.L2.Forms (kv redM InJ aOf fcOf)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} {R : Ranks} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (Ch : Chars X Pr R.m)
  (S : GSplit (Pr := Pr) hc) (u : Pr.Word)
include hX hPr
set_option maxHeartbeats 1000000
namespace Formalism.L2.Col
theorem _root_.solution : IwLoc hc u (colLevS Ch 0) S.sp := by
  intro i v h x hxU
  rw [inv_one, one_mul, mul_one]
  have hbad : v ∈ plUnder X.F Pr.vGs :=
    (th_plUnder_vGs hc hPr v).2 (by fin_cases i; exact Or.inl h; exact Or.inr h)
  have hT : v ∉ plUnder X.F (Pr.vT u) := fun hT =>
    rls_T_notUnder hPr u v ((mem_plUnder_iff_norm hc (rls_vT_iff hX hPr u) (Pr.T u) (hPr.piT_norm u) v).1 hT) hbad
  have hlv := hiw_levelVL_iff hc (R.N 0) (Pr.vT u) v (S.sp i v h) (S.sp_sig i v h) (S.sp_alg i v h) hT x hxU
  have hmem : x ∈ levelVL hc.sig (1 : Matrix (Fin (R.N 0)) (Fin (R.N 0)) X.E) v (baseLb X.E (R.N 0) (Pr.vT u)) →
      (x ∈ levLoc hc (R.N 0) (Pr.vT u) Pr.vGs (colLevS Ch 0).grp v ↔
        ∃ M ∈ (colLevS Ch 0 (gwOf hc hPr i v h)).H, (M : Matrix (Fin (R.N 0)) (Fin (R.N 0)) (kP (gwOf hc hPr i v h).1)).map (S.eK hPr i v h) =
          redM X.F v ((bc (gloPhi v (S.sp i v h)) x : GL (Fin (R.N 0)) (v.adicCompletion X.F)) :
            Matrix (Fin (R.N 0)) (Fin (R.N 0)) (v.adicCompletion X.F))) :=
    fun hx => gco_mem_levLoc hc (R.N 0) (Pr.vT u) Pr.vGs v (S.sp i v h) (S.sp_alg i v h)
      (fun w => (colLevS Ch 0 w).H) (gwOf hc hPr i v h) (S.ker hPr i v h) (gwOf_over hc hPr i v h)
      (gwOf_uniq hc hPr i v h) hT x hx
  have hH : ∀ M : GL (Fin (R.N 0)) (kP (gwOf hc hPr i v h).1), M ∈ (colLevS Ch 0 (gwOf hc hPr i v h)).H ↔
      ∀ p q : Fin (R.N 0), (q < p → (M : Matrix (Fin (R.N 0)) (Fin (R.N 0)) (kP (gwOf hc hPr i v h).1)).map (S.eK hPr i v h) p q = 0) ∧
        (M : Matrix (Fin (R.N 0)) (Fin (R.N 0)) (kP (gwOf hc hPr i v h).1)).map (S.eK hPr i v h) p p = 1 :=
    fun M => (colLevS_mem_iff Ch (Nat.zero_le _) _ (S.eK hPr i v h) M).trans (inLevelZero_iff_unitriangular R _)
  constructor
  · intro hx
    have hlev := levLoc_le_levelVL hc (R.N 0) (Pr.vT u) Pr.vGs _ v hx
    obtain ⟨M, hM, hMx⟩ := (hmem hlev).1 hx
    obtain ⟨g, hg⟩ := hlv.1 hlev
    have hI := (hH M).1 hM
    rw [hMx] at hI
    have hgx : ((bc (algebraMap (v.adicCompletionIntegers X.F) (v.adicCompletion X.F)) g : GL (Fin (R.N 0)) (v.adicCompletion X.F)) :
        Matrix (Fin (R.N 0)) (Fin (R.N 0)) (v.adicCompletion X.F)) =
        ((bc (gloPhi v (S.sp i v h)) x : GL (Fin (R.N 0)) (v.adicCompletion X.F)) :
          Matrix (Fin (R.N 0)) (Fin (R.N 0)) (v.adicCompletion X.F)) := congrArg Units.val hg
    refine Subgroup.mem_map.2 ⟨g, ?_, hg⟩
    apply Subgroup.subset_closure
    intro p q
    exact ⟨fun hqp => by rw [hiw_red, hgx]; exact (hI p q).1 hqp, by rw [hiw_red, hgx]; exact (hI p p).2⟩
  · intro hx
    obtain ⟨g, hgU, hg⟩ := Subgroup.mem_map.1 hx
    have hlev : x ∈ levelVL hc.sig (1 : Matrix (Fin (R.N 0)) (Fin (R.N 0)) X.E) v (baseLb X.E (R.N 0) (Pr.vT u)) :=
      hlv.2 ⟨g, hg⟩
    have hgx : ((bc (algebraMap (v.adicCompletionIntegers X.F) (v.adicCompletion X.F)) g : GL (Fin (R.N 0)) (v.adicCompletion X.F)) :
        Matrix (Fin (R.N 0)) (Fin (R.N 0)) (v.adicCompletion X.F)) =
        ((bc (gloPhi v (S.sp i v h)) x : GL (Fin (R.N 0)) (v.adicCompletion X.F)) :
          Matrix (Fin (R.N 0)) (Fin (R.N 0)) (v.adicCompletion X.F)) := congrArg Units.val hg
    refine (hmem hlev).2 ?_
    obtain ⟨M, hM, hMg⟩ := hiw_closure (κ' := kv X.F v) (S.eK hPr i v h) _ hH
      (redGL (IsLocalRing.maximalIdeal (v.adicCompletionIntegers X.F)) g) hgU
    refine ⟨M, hM, hMg.trans ?_⟩
    funext p q
    rw [← hgx]
    exact hiw_red v g p q
end Formalism.L2.Col
