-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.bw_tie
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:47:41.558603+00:00
-- url     : https://prove2.me/submissions/3402105d-c28b-42f5-a68c-2c79420dfd0d

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Theorems.hex_9a.hex_dd.Thm_Formalism_BasicNotions_D7_mem_locW_iff
import Theorems.hex_cb.hex_62.Thm_Formalism_BasicNotions_D7_val_nonneg_iff
import Theorems.hex_bb.hex_80.Thm_Formalism_L2_Col_Deco_Ok_Lsh_lattice
import Theorems.hex_15.hex_4c.Thm_Formalism_L2_Col_Fields_Ok_f_pos
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs
import Theorems.hex_30.hex_3b.Thm_Formalism_L2_Col_sepElt_of_ok
import Theorems.hex_de.hex_9c.Thm_Formalism_L2_Forms_delSq_shW
import Theorems.hex_a8.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_exists_isLocBasis
import Theorems.hex_21.hex_a4.Thm_GlobalTheory_LvT_Built_ValLat_mem_closure_iff
import Theorems.hex_7c.hex_0e.Thm_GlobalTheory_Mem_Col2_BwLat_dualL_std
import Theorems.hex_49.hex_94.Thm_GlobalTheory_Mem_Col2_BwLat_fnOf_eq
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_Mem_Col2_BwLat_ite_atInf
import Theorems.hex_a3.hex_e9.Thm_GlobalTheory_Mem_Col2_BwLat_lattice_sup_smul
import Theorems.hex_37.hex_9b.Thm_GlobalTheory_Mem_Col2_BwLat_mem_localization_ker
import Theorems.hex_cd.hex_b3.Thm_GlobalTheory_Mem_Col2_BwLat_mem_localization_latticeOf
import Theorems.hex_1a.hex_0e.Thm_GlobalTheory_Mem_Col2_TC_spaces_in_coordinates
import Theorems.hex_8b.hex_53.Thm_GlobalTheory_Mem_FieldsLaws_fields_satisfy_definite_laws
import Theorems.hex_20.hex_cf.Thm_GlobalTheory_exists_comap_eq_or_eq_conj
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Seen
variable {X : Fields} {Pr : Primes X} (hPr : Pr.Ok) (u : Pr.Word)
include hPr
end Seen
end GlobalTheory.Mem.Col2
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Moves2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Moves2
end Formalism.L2.Col
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Seen
variable {X : Fields} {Pr : Primes X} (hPr : Pr.Ok) (u : Pr.Word)
include hPr
end Seen
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Seen
variable {X : Fields} {Pr : Primes X} (hPr : Pr.Ok) (u : Pr.Word)
end Seen
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Seen
variable {X : Fields} {Pr : Primes X} (hPr : Pr.Ok) (u : Pr.Word)
end Seen
end GlobalTheory.Mem.Col2
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem.Col2.BwLat GlobalTheory.LvT.Built.ValLat Formalism.HermitianLatticesTheory
set_option maxHeartbeats 1000000
theorem solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m) (eY : (I.chain l u a).Y i ≃ Formalism.L2.Forms.Fr (I.rec7 l Z) i hi), I.IdY l Z u a i hi eY → BwTieG (D := (I.rec7 l Z)) (I.fm l u a) (B.T u) (I.resT l u a) eY (fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c)) := by
  intro B X I hI hP l Z u a i hi eY hY w hw hs v x
  revert hw hs
  change HeightOneSpectrum (𝓞 B.fields.K) at w
  intro hw hs
  obtain ⟨hG, -, hc⟩ := (spaces_in_coordinates I hI hP l Z).2.2.2 i hi
  have hL := (hc u a).1
  have hX := (GlobalTheory.Mem.FieldsLaws.fields_satisfy_definite_laws B).1
  have hs' : seenC (B.primes X) u w := @of_decide_eq_true _ (Classical.propDecidable _) hs
  have hT : (B.T u).Prime := l.pr.T_prime u
  haveI : Fact (B.T u).Prime := ⟨hT⟩
  have hd : ∀ c, LdG (I.rec7 l Z) i hi (latCrd (I.rec7 l Z) i hi (I.latAt u a i c)) = ((I.stp u a i).rep c).1.1.deco.1.Lsh := by
    intro c
    have h1 := dualL_std (E := B.host.E) (sigD (I.rec7 l Z)).toRingHom (fun x => rfl) ((I.stp u a i).rep c).1.1.deco.1.L
    exact (congrArg₂ (dualL _) hG (hL c)).trans h1
  have hk : ∀ c, LkG (I.rec7 l Z) i hi (PvG (D := I.rec7 l Z) (I.resT l u a) v) (latCrd (I.rec7 l Z) i hi (I.latAt u a i c)) =
      ((I.stp u a i).rep c).1.1.deco.1.L ⊔ v.1.asIdeal • ((I.stp u a i).rep c).1.1.deco.1.Lsh := by
    intro c
    have e : PvG (D := I.rec7 l Z) (I.resT l u a) v = v.1.asIdeal := Ideal.mk_ker (I := (v.1.asIdeal : Ideal (𝓞 B.host.E)))
    exact congrArg₂ (· ⊔ ·) (hL c) (congrArg₂ (· • ·) e (hd c))
  have hlam : lamTG (D := I.rec7 l Z) (I.fm l u a) i = GlobalTheory.Mem.Col2.lamT (B.hcW u) i := by
    funext τ
    show Formalism.L2.Forms.shW (Examples₂.lamOf (B.hcW u τ) i) ((i * (B.R.t + 1) / 2 : ℕ) : ℤ) =
      GlobalTheory.Mem.Col2.shW (Examples₂.lamOf (B.hcW u τ) i) (-((i : ℤ) * (((B.R.t + 1) / 2 : ℕ) : ℤ)))
    obtain ⟨k, hk⟩ := B.R.t_odd
    have e1 : (B.R.t + 1) / 2 = k + 1 := by omega
    have e2 : i * (B.R.t + 1) / 2 = i * (k + 1) := by
      rw [show B.R.t + 1 = (k + 1) * 2 by omega, ← mul_assoc, Nat.mul_div_cancel _ two_pos]
    unfold Formalism.L2.Forms.shW GlobalTheory.Mem.Col2.shW
    congr 1
    funext j
    rw [e1, e2, Nat.cast_mul, sub_eq_add_neg]
  have hemb : Formalism.L2.Forms.embT (I.rec7 l Z) = embAt B.embLL B.fields.emb := by
    funext τ
    ext y
    show B.host.φ₀ _ = _
    rw [← B.embE_φ₀]
    rfl
  have hint : ∀ P, P ∈ IntSpan (I.rec7 l Z) w ((I.fm l u a).lam i) ↔
      ∃ z₀ ∈ localization₂ w.asIdeal (delStd B.LL (GlobalTheory.Mem.Col2.lamT (B.hcW u) i)), P = MvPolynomial.map B.embLL z₀ := by
    intro P
    have h := mem_closure_iff (I.rec7 l Z).what₂.embLL ((I.rec7 l Z).plEq w) (intW (I.rec7 l Z).what₂.places w)
      ((I.rec7 l Z).val_nonneg_iff w) (lamTG (D := I.rec7 l Z) (I.fm l u a) i) P
    simp only [lamTG, delSq_shW] at h
    rw [← hlam]
    exact h
  have hfin : Finite (I.stp u a i).Cl := by
    haveI := ((l.ch u a).step i).fin_orb
    exact Finite.instSigma
  have h1 : x ∈ (I.fm l u a).Bw i w v ↔ ∀ c, x.1 c ∈ localization₂ w.asIdeal
      (delAtr B.fields.emb (GlobalTheory.Mem.Col2.lamT (B.hcW u) i) (((I.stp u a i).rep c).1.1.deco.1.LshKer v)) :=
    ((I.rec7 l Z).mem_locW_iff w _ x).trans
      (mem_localization_latticeOf (I.stp u a i) B.fields.emb (GlobalTheory.Mem.Col2.lamT (B.hcW u) i) ((l.fmL u a).fam i) _ w x)
  refine h1.trans (forall_congr' fun c => ?_)
  have key : ∀ Bm Bm' : GL (Fin (B.R.N i)) B.host.E,
      IsLocBasis (B.T u) (((I.stp u a i).rep c).1.1.deco.1.Lsh : Set _) Bm →
      IsLocBasis (B.T u) ((((I.stp u a i).rep c).1.1.deco.1.L ⊔ v.1.asIdeal • ((I.stp u a i).rep c).1.1.deco.1.Lsh :
        Submodule (𝓞 B.host.E) _) : Set _) Bm' →
      (x.1 c ∈ localization₂ w.asIdeal
        (delAtr B.fields.emb (GlobalTheory.Mem.Col2.lamT (B.hcW u) i) (((I.stp u a i).rep c).1.1.deco.1.LshKer v)) ↔
      ∃ P ∈ IntSpan (I.rec7 l Z) w ((I.fm l u a).lam i), ∀ z, (I.fm l u a).emb i x c z =
        fnOf _ (shiftOf (lamTG (D := I.rec7 l Z) (I.fm l u a) i))
          (fun τ => @ite _ (τ = (I.fm l u a).tauOf w v) (Classical.propDecidable _)
            (atInf (Formalism.L2.Forms.embT (I.rec7 l Z)) (Bm'⁻¹ : GL (Fin (B.R.N i)) B.host.E).1 τ)
            (atInf (Formalism.L2.Forms.embT (I.rec7 l Z)) (Bm⁻¹ : GL (Fin (B.R.N i)) B.host.E).1 τ)) P (eY z)) := by
    intro Bm Bm' hB hB'
    refine (mem_localization_ker B.fields.emb B.embLL (GlobalTheory.Mem.Col2.lamT (B.hcW u) i) w hT (T_mem_vT l.pr u) (tauAt l.pr u w)
      (fun P => seesP_tauAt l.pr u hX hs' P) ((I.stp u a i).rep c).1.1.deco.2 (sepElt_of_ok l.pr u) v hB hB' (x.1 c)).trans ?_
    constructor
    · rintro ⟨z, hz, e⟩
      refine ⟨_, (hint _).2 ⟨z, hz, rfl⟩, fun y => (congrFun e y).trans ?_⟩
      exact fnOf_eq (congrArg shiftOf hlam.symm) (fun τ => ite_atInf _ _ hemb.symm _ _ τ) _ _ _ (hY y).symm
    · rintro ⟨P, hP, e⟩
      obtain ⟨z, hz, rfl⟩ := (hint P).1 hP
      refine ⟨z, hz, funext fun y => (e y).trans ?_⟩
      exact fnOf_eq (congrArg shiftOf hlam) (fun τ => ite_atInf _ _ hemb _ _ τ) _ _ _ (hY y)
  constructor
  · intro h Bm Bm' hB hB'
    rw [hd c] at hB
    rw [hk c] at hB'
    exact (key Bm Bm' hB hB').1 h
  · intro h
    have l1 := ((I.stp u a i).rep c).1.1.deco.2.Lsh_lattice
    have l2 := lattice_sup_smul ((I.stp u a i).rep c).1.1.deco.2 v.1.asIdeal
    obtain ⟨Bm, hB⟩ := Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.exists_isLocBasis (B.T u) B.host.E _ l1.fg l1.span_eq_top
    obtain ⟨Bm', hB'⟩ := Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.exists_isLocBasis (B.T u) B.host.E _ l2.fg l2.span_eq_top
    exact (key Bm Bm' hB hB').2 (h Bm Bm' (by rw [hd c]; exact hB) (by rw [hk c]; exact hB'))
