-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.BwLat.isBasisAt_of_isLocBasis
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:08:13.039696+00:00
-- url     : https://prove2.me/submissions/dcd10ca4-083e-4411-869a-d16ef18fcf7a

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Theorems.hex_61.hex_61.Thm_Formalism_L2_DIV_mem_localized_columnLattice_iff
import Theorems.hex_2e.hex_3d.Thm_GlobalTheory_Mem_Col2_BwLat_natCast_notMem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
private theorem portHelper6e0f9d7567e1 {W : Type*} [AddCommGroup W] [Module (𝓞 E) W] (P : HeightOneSpectrum (𝓞 E))
    (L : Submodule (𝓞 E) W) (x : W) :
    x ∈ localization₂ P.asIdeal L ↔ ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ s • x ∈ L := by
  constructor
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, hx⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, hx⟩
end Lemmas
end Formalism.L2.Col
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.BwLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.LvT.Built.ValLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem solution {T : ℕ} (hT : T.Prime) (Q : HeightOneSpectrum (𝓞 E)) (hQ : (T : 𝓞 E) ∈ Q.asIdeal)
    {L : Submodule (𝓞 E) (Fin n → E)} {B : GL (Fin n) E} (h : IsLocBasis T (L : Set (Fin n → E)) B) : IsBasisAt Q L B := by
  classical
  unfold IsBasisAt
  ext x
  rw [mem_localized_columnLattice_iff]
  constructor
  · intro hx a
    obtain ⟨t, ht, hx⟩ := (Formalism.L2.Col.portHelper6e0f9d7567e1 Q _ _).1 hx
    obtain ⟨s, hs, h2⟩ := (h (t • x)).1 ⟨1, hT.not_dvd_one, by simpa using hx⟩
    refine (Formalism.L2.Col.portHelper6e0f9d7567e1 Q _ _).2 ⟨(s : 𝓞 E) * t, fun hm => (Q.isPrime.mem_or_mem hm).elim (natCast_notMem hT Q hQ hs) ht, ?_⟩
    obtain ⟨r, hr⟩ := h2 a
    refine Submodule.mem_one.2 ⟨r, hr.trans ?_⟩
    rw [← algebraMap_smul E t x, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul, map_natCast, mul_assoc]
  · intro hx
    choose t ht hx using fun a => (Formalism.L2.Col.portHelper6e0f9d7567e1 Q _ _).1 (hx a)
    have ht' : ∏ a, t a ∉ Q.asIdeal := fun hm => by
      obtain ⟨a, -, ha⟩ := (Ideal.IsPrime.prod_mem_iff (hp := Q.isPrime)).1 hm
      exact ht a ha
    obtain ⟨s, hs, h2⟩ := (h ((∏ a, t a) • x)).2 ⟨1, hT.not_dvd_one, fun a => by
      have h3 := Submodule.smul_mem _ (∏ b ∈ Finset.univ.erase a, t b) (hx a)
      rw [smul_smul, Finset.prod_erase_mul _ _ (Finset.mem_univ a)] at h3
      obtain ⟨r, hr⟩ := Submodule.mem_one.1 h3
      refine ⟨r, hr.trans ?_⟩
      rw [← algebraMap_smul E _ x, Matrix.mulVec_smul, Algebra.smul_def, Nat.cast_one, one_mul]
      rfl⟩
    refine (Formalism.L2.Col.portHelper6e0f9d7567e1 Q _ _).2 ⟨(s : 𝓞 E) * ∏ a, t a,
      fun hm => (Q.isPrime.mem_or_mem hm).elim (natCast_notMem hT Q hQ hs) ht', ?_⟩
    rw [mul_smul, Nat.cast_smul_eq_nsmul]
    rwa [Nat.cast_smul_eq_nsmul] at h2
