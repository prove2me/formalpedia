-- Prove2me | solution 1 for GlobalTheory.T.psiLevelPairCompatible_of_columnLevels
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:02:19.590798+00:00
-- url     : https://prove2.me/submissions/feb7402a-2a53-4165-a228-6a1187c94b91

import Mathlib
import Definitions.hex_08.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiLevelPairCompatibleOfColumnLevels
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_a2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiLevelPairCompatibleOfColumnLevelsStatement
import Definitions.hex_b2.hex_3a.Def_Formalism_LocalToGlobal_Columns_LevGSym
import Theorems.hex_50.hex_f0.Thm_Formalism_L2_Col_HPsymF_eq_comap_unipSym
import Theorems.hex_64.hex_42.Thm_Formalism_L2_Col_chiSym_eq_symHom
import Theorems.hex_29.hex_f1.Thm_Formalism_L2_Col_r_eq_sym
import Theorems.hex_71.hex_5b.Thm_Formalism_L2_DIV_absNorm_eq_of_res
import Theorems.hex_d2.hex_2d.Thm_GlobalTheory_Mem_PsiTie_baseLevel_character_preserved_placewiseIdentity
import Theorems.hex_2d.hex_16.Thm_GlobalTheory_Mem_PsiTie_ofLocal_chi_apply
import Theorems.hex_22.hex_63.Thm_GlobalTheory_Mem_PsiTie_symPos_eq_symm
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_Mem_R3_psiC_of_mem
import Theorems.hex_b2.hex_33.Thm_P2M_GlobalTheory_Mem_PsiTie_piChar_apply__1974814b1fe3
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
namespace GlobalTheory.Mem.PsiTie
theorem symPos_entries_iff {κ : Type} [CommRing κ] {r k rS : ℕ} (hr : k + rS ≤ r) (M y : GL (Fin r) κ) :
    (∀ i j : Fin r, (M : Matrix (Fin r) (Fin r) κ) (symPos r rS k i) (symPos r rS k j) =
      (y : Matrix (Fin r) (Fin r) κ) i j) ↔ Formalism.L2.Col.toSymOrd κ r k rS M = y := by
  simp only [symPos_eq_symm hr]
  constructor
  · intro h
    exact Units.ext (Matrix.ext fun i j => by rw [Formalism.L2.Col.toSymOrd_val]; exact h i j)
  · rintro rfl i j
    rfl
end GlobalTheory.Mem.PsiTie
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
namespace GlobalTheory.Mem.PsiTie
theorem sym_tie {X : Formalism.L2.Col.Fields} {Pr : Formalism.L2.Col.Primes X} {R : Ranks} (Ch : Formalism.L2.Col.Chars X Pr R.m)
    {T : Finset (Pl X.E)} (hT : T = Pr.vGs) (e : Formalism.L2.Col.G0 X.E Pr.vGs R.r ≃* G0 T R.r)
    (he : ∀ g P (h : P ∈ Pr.vGs) (h' : P ∈ T), e g ⟨P, h'⟩ = g ⟨P, h⟩)
    (ψ : ∀ PP : Pl X.E, AddChar (kP PP) X.K) (hψ : ∀ P (h : P ∈ Pr.vGs), ψ P = Ch.psi0 ⟨P, h⟩) :
    (∀ g, g ∈ (Formalism.L2.Col.rPsymF Ch).grp ↔ ∃ y ∈ (PsharpSym T R.r R.rS R.k ψ).H, ∀ (PP : ↥T) (i j : Fin R.r),
      ((e g PP : GL (Fin R.r) (kP PP.1)) : Matrix (Fin R.r) (Fin R.r) (kP PP.1)) (symPos R.r R.rS R.k i) (symPos R.r R.rS R.k j) =
        ((y PP : GL (Fin R.r) (kP PP.1)) : Matrix (Fin R.r) (Fin R.r) (kP PP.1)) i j) ∧
    ∀ (g : (Formalism.L2.Col.rPsymF Ch).grp) (y : (PsharpSym T R.r R.rS R.k ψ).H), (∀ (PP : ↥T) (i j : Fin R.r),
      ((e g PP : GL (Fin R.r) (kP PP.1)) : Matrix (Fin R.r) (Fin R.r) (kP PP.1)) (symPos R.r R.rS R.k i) (symPos R.r R.rS R.k j) =
        (((y : G0 T R.r) PP : GL (Fin R.r) (kP PP.1)) : Matrix (Fin R.r) (Fin R.r) (kP PP.1)) i j) →
      (Formalism.L2.Col.rPsymF Ch).chr g = (PsharpSym T R.r R.rS R.k ψ).chi y := by
  subst hT
  have hid : ∀ g, e g = g := fun g => funext fun P => he g P.1 P.2 P.2
  have hr : R.k + R.rS ≤ R.r := by have := Formalism.L2.Col.r_eq_sym R; omega
  refine ⟨fun g => ?_, fun g y hgy => ?_⟩
  · rw [hid]
    constructor
    · intro hg
      refine ⟨fun PP => Formalism.L2.Col.toSymOrd _ R.r R.k R.rS (g PP), (Subgroup.mem_pi _).2 fun PP _ => ?_,
        fun PP => (symPos_entries_iff hr _ _).2 rfl⟩
      have := (Subgroup.mem_pi _).1 hg PP (Set.mem_univ _)
      change g PP ∈ Formalism.L2.Col.HPsymF _ R.r R.k R.rS at this
      rw [Formalism.L2.Col.HPsymF_eq_comap_unipSym, Subgroup.mem_comap] at this
      exact this
    · rintro ⟨y, hy, hyg⟩
      refine (Subgroup.mem_pi _).2 fun PP _ => ?_
      change g PP ∈ Formalism.L2.Col.HPsymF _ R.r R.k R.rS
      rw [Formalism.L2.Col.HPsymF_eq_comap_unipSym, Subgroup.mem_comap, (symPos_entries_iff hr _ _).1 (hyg PP)]
      exact (Subgroup.mem_pi _).1 hy PP (Set.mem_univ _)
  · rw [hid] at hgy
    have h1 := piChar_apply' (fun w => (Formalism.L2.Col.rPsymF Ch w).H) (fun w => (Formalism.L2.Col.rPsymF Ch w).lam) g
    have h2 := ofLocal_chi_apply (fun PP : ↥Pr.vGs => unipSym (kP PP.1) R.r R.rS R.k)
      (fun PP => addCharHom (ψ PP.1) (symHom (kP PP.1) R.r R.rS R.k)) y
    refine h1.trans (Eq.trans ?_ h2.symm)
    refine Finset.prod_congr rfl fun w _ => ?_
    have hy : (y : G0 Pr.vGs R.r) w = Formalism.L2.Col.toSymOrd _ R.r R.k R.rS ((g : Formalism.L2.Col.G0 X.E Pr.vGs R.r) w) :=
      ((symPos_entries_iff hr _ _).1 (hgy w)).symm
    have hM : Formalism.L2.Col.toSymOrd _ R.r R.k R.rS ((g : Formalism.L2.Col.G0 X.E Pr.vGs R.r) w) ∈ unipSym (kP w.1) R.r R.rS R.k := by
      rw [← hy]; exact (Subgroup.mem_pi _).1 y.2 w (Set.mem_univ _)
    apply Units.ext
    have e1 := Formalism.L2.Col.chiSym_eq_symHom (Ch.psi0 w) R.r R.k R.rS
      ⟨_, Formalism.L2.Col.mem_HPsymF.1 ((Subgroup.mem_pi _).1 g.2 w (Set.mem_univ _))⟩ hM
    refine e1.trans ?_
    rw [hψ w.1 w.2]
    congr 2
    exact Subtype.ext hy.symm
end GlobalTheory.Mem.PsiTie
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
namespace GlobalTheory.Mem.PsiTie
theorem psiPPTie_of_levOf : ∀ (X : Stages) (px : PreX X.B.toPre) (I : Col2.ColIn X.B px) (U : Set I.ι) (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (eG : Gc X.B px ≃* G0 L.Pg X.toD7.R.r) (cG : G0 L.Pg X.toD7.R.r ≃* G0g X.toD7.nd) (plg : (Σ k : Fin 2, X.toD7.nd.PlG k) ≃ L.Pg) (iso : ∀ kv : (Σ k : Fin 2, X.toD7.nd.PlG k), ZMod (X.toD7.host.g kv.1) ≃+* kP (plg kv).1), I.Ok → LevOf X I U L → IsPlacewiseIdentity X (px := px) eG → (∀ kv, ((plg kv : L.Pg) : Pl X.toD7.host.E) = X.toD7.naut.plGw kv.1 kv.2) → (∀ g kv, eG g (plg kv) = Formalism.UG.bc (iso kv : ZMod (X.toD7.host.g kv.1) →+* kP (plg kv).1) ((eG.trans cG) g kv)) → PsiPPTie X.toD7 (lev0 I) (chr0 I) (lev1 I) (chr1 I) (eG.trans cG) := by
  intro X px I U L eG cG plg iso hOk hLev hId hpl hbc
  have hψ : ∀ P (h : P ∈ (X.B.primes px).vGs), psiC I P = I.Ch.psi0 ⟨P, h⟩ := fun P h => psiC_of_mem I h
  have hP0 := baseLevel_character_preserved_placewiseIdentity (S := (X.B.primes px).vGs) hLev.Pg eG (fun g P h h' => hId g P h h') (psiC I)
  have hS := sym_tie I.Ch hLev.Pg eG (fun g P h h' => hId g P h h') (psiC I) hψ
  refine ⟨L.Pg, plg, fun kv => (iso kv).symm, psiC I, eG, ?_, ?_⟩
  · refine ⟨hpl, ?_, ?_, hP0.1, hP0.2, hS.1, hS.2⟩
    · intro g kv
      rw [hbc g kv]
      apply Units.ext
      ext i j
      simp [Matrix.GeneralLinearGroup.map, Formalism.UG.bc]
    · intro PP hPP
      rw [hLev.Pg] at hPP
      rw [psiC_of_mem I hPP]
      exact hOk.ch_ok.psi_zero_nontrivial_character _
  · intro kv c b hb
    have hw : ((plg kv : L.Pg) : Pl X.toD7.host.E) ∈ (X.B.primes px).vGs := hLev.Pg ▸ (plg kv).2
    have h := hOk.weil ⟨_, hw⟩ c b hb
    rw [psiC_of_mem I hw]
    refine h.trans ?_
    have hq : Formalism.L2.Col.qOf ((⟨_, hw⟩ : {w // w ∈ (X.B.primes px).vGs}) : Pl X.B.fields.E) = X.toD7.host.g kv.1 :=
      absNorm_eq_of_res X.toD7 (iso kv).symm
    rw [hq]
end GlobalTheory.Mem.PsiTie
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
theorem solution : ∀ (X : Stages) (px : PreX X.B.toPre) (I : Col2.ColIn X.B px) (U : Set I.ι) (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (eG : Gc X.B px ≃* G0 L.Pg X.toD7.R.r) (cG : G0 L.Pg X.toD7.R.r ≃* G0g X.toD7.nd) (plg : (Σ k : Fin 2, X.toD7.nd.PlG k) ≃ L.Pg) (iso : ∀ kv : (Σ k : Fin 2, X.toD7.nd.PlG k), ZMod (X.toD7.host.g kv.1) ≃+* kP (plg kv).1), I.Ok → LevOf X I U L → IsPlacewiseIdentity X (px := px) eG → (∀ kv, ((plg kv : L.Pg) : Pl X.toD7.host.E) = X.toD7.naut.plGw kv.1 kv.2) → (∀ g kv, eG g (plg kv) = Formalism.UG.bc (iso kv : ZMod (X.toD7.host.g kv.1) →+* kP (plg kv).1) ((eG.trans cG) g kv)) → PsiPPTie X.toD7 (lev0 I) (chr0 I) (lev1 I) (chr1 I) (eG.trans cG) := by
  first | exact @GlobalTheory.Mem.PsiTie.psiPPTie_of_levOf | exact GlobalTheory.Mem.PsiTie.psiPPTie_of_levOf | (intros; apply GlobalTheory.Mem.PsiTie.psiPPTie_of_levOf <;> assumption)
