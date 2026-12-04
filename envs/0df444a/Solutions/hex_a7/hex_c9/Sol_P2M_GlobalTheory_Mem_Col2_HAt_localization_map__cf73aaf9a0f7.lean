-- Prove2me | solution 1 for P2M_GlobalTheory_Mem_Col2_HAt_localization_map__cf73aaf9a0f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:47:00.269595+00:00
-- url     : https://prove2.me/submissions/63eb33e3-c6c0-4ca1-819e-1589cb60fecc

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.HAt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (A : AtTTied u) (P : ∀ i hi, LvTied u A i hi)
variable {e : (D.mem u).A.vT ≃ {v : HeightOneSpectrum (𝓞 D.host.F) // (((D.mem u).A.T : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal}}
  {eF : ∀ v : (D.mem u).A.vT, (D.mem u).A.Fv v ≃+* (𝓞 D.host.F ⧸ (e v).1.asIdeal)}
namespace GlobalTheory.Mem.Col2.HAt
theorem _root_.solution {i : ℕ} (hi : i ≤ D.R.m) (q : Ideal (𝓞 D.host.E)) [q.IsPrime] (L : Submodule (𝓞 D.host.E) (D.sp.X i).V) :
    (Formalism.HermitianLatticesTheory.localization₂ q L).map ((crdN D i hi : (D.sp.X i).V →ₗ[D.host.E] (Fin (D.R.N i) → D.host.E)).restrictScalars (𝓞 D.host.E)) =
      Formalism.HermitianLatticesTheory.localization₂ q (L.map ((crdN D i hi : (D.sp.X i).V →ₗ[D.host.E] (Fin (D.R.N i) → D.host.E)).restrictScalars (𝓞 D.host.E))) := by
  ext x
  constructor
  · rintro ⟨y, ⟨s, hs, hy⟩, rfl⟩
    exact ⟨s, hs, ⟨_, hy, crdN_osmul i hi s y⟩⟩
  · rintro ⟨s, hs, ⟨y, hy, e⟩⟩
    refine ⟨(crdN D i hi).symm x, ⟨s, hs, ?_⟩, (crdN D i hi).apply_symm_apply x⟩
    have e2 : s • (crdN D i hi).symm x = y := by
      apply (crdN D i hi).injective
      rw [crdN_osmul, LinearEquiv.apply_symm_apply]
      exact e.symm
    rw [e2]
    exact hy
end GlobalTheory.Mem.Col2.HAt
