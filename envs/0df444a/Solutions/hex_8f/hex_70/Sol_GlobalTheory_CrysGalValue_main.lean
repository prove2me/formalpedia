-- Prove2me | solution 1 for GlobalTheory.CrysGalValue.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:33:21.292484+00:00
-- url     : https://prove2.me/submissions/14ca84e5-1c54-4b7a-93ed-5fd6ca78cb88

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Definitions.hex_57.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisMatrixEqCrystalChangeOfBasisValue
import Theorems.hex_90.hex_63.Thm_GlobalTheory_CrysGalValue_toW_bas
import Theorems.hex_ce.hex_6a.Thm_GlobalTheory_CrysGalValue_isLMat_of_single
import Theorems.hex_c1.hex_7c.Thm_GlobalTheory_CrysGalValue_kappa_act
import Theorems.hex_b2.hex_59.Thm_GlobalTheory_CrysGalValue_value_eq
import Theorems.hex_6d.hex_f4.Thm_P2M_GlobalTheory_CrysGalValue_exists_coord__61fa88e1161c
import Theorems.hex_ef.hex_0b.Thm_GlobalTheory_BKReal_OfCrystal_kappa_mulZ
import Theorems.hex_32.hex_9f.Thm_GlobalTheory_BKReal_OfCrystal_kappa_smul
import Theorems.hex_b5.hex_d8.Thm_GlobalTheory_BKReal_frobOA_tmul
import Theorems.hex_2b.hex_c6.Thm_GlobalTheory_BKReal_toW_mem_MA
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysGalValue
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] {P : PhiMod O K l e a ι} {T : LocLat G ℚ_[l] K O}
namespace GlobalTheory.CrysGalValue
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) (ι : Type) [Fintype ι] [DecidableEq ι] (P : PhiMod O K l e a ι) (T : Lat a O K ϖ) (I : Ident t ϖ P T), letI := zlLat T; ∀ (E : FCrys l ↥(OL (ϖ.field a))) (jA : E.M (ainfObj (ϖ.field a)) →ₛₗ[(inclW l).comp (ainfId (ϖ.field a)).toRingHom] (WCb l ⊗[ℤ_[l]] ↥T.L.T)), Realises (ϖ.field a) E (ainfObj _) (ainfId _) ↥T.L.T (actZ T) jA → (∀ y : TW (OW l O) T, (∃ x : E.M (ϖ.prism a), y = kappa T (jA (E.tr (ϖ.toAinf a) x))) ↔ ∃ (m : Vec K a ι) (hm : m ∈ P.M), y = I.j (toW t ϖ P ⟨m, mem_ME_of_mem_M hm⟩)) → ∀ (oE : O → FHom E E), (∀ (c : O) (x : E.M (ainfObj (ϖ.field a))), jA ((oE c).u (ainfObj (ϖ.field a)) x) = (OfCrystal.mulZ T c).lTensor (WCb l) (jA x)) → ∀ (b : ι → E.M (ϖ.prism a)), (∀ j, ∃ hm : (bas j : Vec K a ι) ∈ P.M, kappa T (jA (E.tr (ϖ.toAinf a) (b j))) = I.j (toW t ϖ P ⟨bas j, mem_ME_of_mem_M hm⟩)) → ∀ (PP : Obj l ↥(OL (ϖ.field a))) (p₀ p₁ : GlobalTheory.Prism.Hom (ϖ.prism a) PP), ∀ (Q : Type) [Fintype Q] (c : ι → ι → Q → O) (y : ι → ι → Q → PP.A), (∀ j, E.tr p₁ (b j) = ∑ i, ∑ q, y i j q • (oE (c i j q)).u PP (E.tr p₀ (b i))) → ∀ (Cr : Obj l ↥(OL (ϖ.field a))) (eC : Cr.A ≃+* Per.Acris l) (h : GlobalTheory.Prism.Hom (ainfObj (ϖ.field a)) Cr), (∀ x : Ainf l, eC (h.f x) = ainfToAcris l (WittVector.frobenius x)) → ∀ (g : ↥(GK (ϖ.field a))) (ev : GlobalTheory.Prism.Hom PP Cr), ev.comp p₀ = h.comp (ϖ.toAinf a) → ev.comp p₁ = (h.comp (ainfHom (ϖ.field a) g)).comp (ϖ.toAinf a) → ∃ Γ, I.IsLMat (g : GQ l) g Γ ∧ ∀ i j, toOCr l O (Γ i j) = ∑ q, c i j q ⊗ₜ[ℤ_[l]] eC (ev.f (y i j q)) := by
  intro l _ a e _ _ O K _ _ _ _ _ _ _ _ _ t ϖ ι _ _ P T I
  letI := zlLat T
  intro E jA H him oE hoE b hb PP p₀ p₁ Q _ c y hy Cr eC h hh g ev h₀ h₁
  have hJ0 : ∃ J : E.M (ainfObj (ϖ.field a)) →+ (ι → OW l O), ∀ x, I.j (J x) = kappa T (jA x) :=
    ⟨I.j.symm.toAddMonoidHom.comp ((kappa T).comp jA.toAddMonoidHom), fun x => I.j.apply_symm_apply _⟩
  obtain ⟨J, hJ⟩ := hJ0
  have hJs : ∀ (w : (ainfObj (ϖ.field a)).A) x,
      J (w • x) = inclO l O ((1 : O) ⊗ₜ[ℤ_[l]] ainfId (ϖ.field a) w) • J x := fun w x => I.j.injective (by
    rw [map_smul I.j, hJ, hJ]
    exact (congrArg (kappa T) (jA.map_smulₛₗ w x)).trans (OfCrystal.kappa_smul T _ _))
  have hJo : ∀ (o : O) x, J ((oE o).u _ x) = o • J x := fun o x => I.j.injective (by
    rw [LinearMapClass.map_smul_of_tower, hJ, hJ, hoE, OfCrystal.kappa_mulZ])
  have hJb : ∀ j, J (E.tr (ϖ.toAinf a) (b j)) = Pi.single j 1 := fun j => I.j.injective (by
    obtain ⟨hm, h1⟩ := hb j
    rw [hJ, h1, toW_bas])
  have hJg : ∀ x, J (E.tr (ainfHom (ϖ.field a) g) x) = I.act (g : GQ l) g (J x) := fun x => I.j.injective (by
    rw [I.j_act, hJ, hJ]
    exact (congrArg (kappa T) (H.j_act g x)).trans (kappa_act T _ _ _))
  have hκ0 := exists_coord' (E.tr_bc (ϖ.toAinf a)) (inclO l O) inclO_injective
    (fun w => (1 : O) ⊗ₜ[ℤ_[l]] ainfId (ϖ.field a) w) J hJs fun x => by
      obtain ⟨m, hm, h1⟩ := (him _).1 ⟨x, rfl⟩
      rw [I.j.injective ((hJ _).trans h1)]
      exact toW_mem_MA t ϖ P hm
  obtain ⟨κ, hκ, hκs, hκo, hκb⟩ := hκ0
  refine ⟨_, isLMat_of_single I _ g
    (fun j => κ (E.tr (ainfHom (ϖ.field a) g) (E.tr (ϖ.toAinf a) (b j)))) fun j => ?_, fun i j => ?_⟩
  · exact (congrArg (I.act (g : GQ l) g) (hJb j).symm).trans ((hJg _).symm.trans (hκ _).symm)
  · refine (value_eq E oE b _ _ p₀ p₁ h ev h₀ h₁ c y hy ((toOCr l O).comp (frobOA l O)) _
      ((Algebra.TensorProduct.includeRight : Per.Acris l →ₐ[ℤ_[l]] OCr l O).toRingHom.comp eC.toRingHom)
      (fun w => (congrArg (toOCr l O) (frobOA_tmul 1 w)).trans
        (congrArg (fun z : Per.Acris l => (1 : O) ⊗ₜ[ℤ_[l]] z) (hh w).symm)) κ hκs
      (fun o x => hκo o _ _ (hJo o x)) (fun k => hκb k _ (hJb k)) i j).trans
      (Finset.sum_congr rfl fun q _ => ?_)
    exact congrArg (fun o : O => o ⊗ₜ[ℤ_[l]] eC (ev.f (y i j q))) (mul_one (c i j q))
end GlobalTheory.CrysGalValue
