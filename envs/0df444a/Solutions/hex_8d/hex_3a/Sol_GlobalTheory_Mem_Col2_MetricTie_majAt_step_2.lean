-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.MetricTie.majAt_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:28:06.521633+00:00
-- url     : https://prove2.me/submissions/7e85f82f-9975-4373-9449-8f9552767ddf

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_9e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightLawGoodOfFieldEmbedding
import Definitions.hex_39.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawNormClassSumFock
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Theorems.hex_02.hex_56.Thm_GlobalTheory_Mem_Col2_MetricTie_majAt_classSum
import Theorems.hex_7b.hex_38.Thm_GlobalTheory_Mem_Col2_MetricTie_nfAll_conj
import Theorems.hex_67.hex_74.Thm_GlobalTheory_Mem_Col2_MetricTie_map_pairVr_rat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_f8.hex_91.Thm_GlobalTheory_Mem_LatGood_hasRatBasis
import Theorems.hex_d1.hex_dc.Thm_GlobalTheory_Mem_LatGood_step_gram_posDef
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.MetricTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.DivisionValues Matrix
open scoped ComplexOrder
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
namespace GlobalTheory.Mem.Col2.MetricTie
theorem _root_.solution (S : GStep E K n) (hF : FOk emb σ) (hS : S.Ok) (h : (S.fam emb lam).Ok) [inst : Fintype S.Cl] (s : K →+* ℂ)
    (x : (S.hlat emb lam h).V) :
    (Formalism.HermitianLatticesTheory.majAt (S.hlat emb lam h).b (S.hlat emb lam h).X (InfinitePlace.mk s) x x).re =
      ∑ c : S.Cl, (((Nat.card (S.Stab c) : ℕ) : ℂ)⁻¹).re *
        (nfAll lam (MvPolynomial.map s (x.1 c).1) (MvPolynomial.map s (x.1 c).1)).re := by
  have h1 := majAt_classSum (S.csd emb lam h) (LatGood.hasRatBasis S emb σ lam hF hS h) (InfinitePlace.mk s)
    (LatGood.step_gram_posDef S emb σ lam hF hS h _) (nfL lam) ((mapS _).domRestrict (VV K lam))
    (fun F F' hr => map_pairVr_rat emb lam _ F F' hr) x
  refine (congrArg Complex.re h1).trans ?_
  have hi : inst = (S.csd emb lam h).finCl := Subsingleton.elim _ _
  subst hi
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h2 : (S.csd emb lam h).wt c = Nat.card (S.Stab c) := (@Nat.card_eq_fintype_card _ (_)).symm
  rw [h2, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.ofReal_re]
  congr 1
  show (nfAll lam (MvPolynomial.map (InfinitePlace.mk s).embedding (x.1 c).1)
    (MvPolynomial.map (InfinitePlace.mk s).embedding (x.1 c).1)).re = _
  rcases InfinitePlace.embedding_mk_eq s with e | e
  · rw [e]
  · have e' : ComplexEmbedding.conjugate s = (starRingEnd ℂ).comp s := RingHom.ext fun _ => rfl
    rw [e, e', ← MvPolynomial.map_map, nfAll_conj, Complex.conj_re]
end GlobalTheory.Mem.Col2.MetricTie
