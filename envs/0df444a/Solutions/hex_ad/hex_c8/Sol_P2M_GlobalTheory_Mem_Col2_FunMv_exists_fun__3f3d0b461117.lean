-- Prove2me | solution 1 for P2M_GlobalTheory_Mem_Col2_FunMv_exists_fun__3f3d0b461117
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:04:05.508564+00:00
-- url     : https://prove2.me/submissions/e5da2cda-f7d6-4ea5-ad80-a3ba611f489c

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Definitions.hex_68.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfLastCoordinateDilationOnePrime
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Definitions.hex_7a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeFunctionalsEqMovedLevelFunctionals
import Theorems.hex_42.hex_e9.Thm_GlobalTheory_Mem_Col2_FunMv_exists_fun
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_c0.hex_f1.Thm_GlobalTheory_Mem_Dil_val_coord_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FunMv
open GlobalTheory.Mem.Dil GlobalTheory.Mem.Col2.DilPt
open scoped TensorProduct
namespace GlobalTheory.Mem.Col2.FunMv
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
    (hc : Formalism.BasicNotions.CMData F E) {n T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {J : Matrix (Fin n) (Fin n) E} (hJ : J = 1)
    (S : Formalism.L2.Forms.StepLevel F E hc.sig J T f bad) (π : 𝓞 E) (P : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 F))
    (hLb : ∀ x, x ∈ S.Lb ↔ ∀ j : Fin n, ∃ r : 𝓞 E, x j = (r : E) ∧ (j.1 + 1 = n → π ∣ r))
    (hv : (T : 𝓞 F) ∈ v.asIdeal) (hP : P.under (𝓞 F) = v)
    (hw : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v → w = P ∨ w = conjPrime₂ P)
    (h2 : π ∉ P.asIdeal ^ 2) (h3 : π ∉ (conjPrime₂ P).asIdeal)
    (hk : ∀ t t' : latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) J S.Lb)),
      t'.1 = Formalism.UG.inclE (F := F) (v.adicCompletion F) (π : E) • t.1 → S.fT v hv t' = 0)
    (hT : T.Prime) (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = T) (r : Fin n) (hr : r.1 + 1 = n) :
    ∃ ι₀ : S.fM v hv →+ 𝓞 E ⧸ P.asIdeal, (∀ s c, HasRes P (psi v P hP (s.1 r)) c → ι₀ (S.fT v hv s) = c) ∧
      ∀ (s : latS (F := F) (v.adicCompletion F) (intV E v) (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) J S.Lb))) (j : Fin n),
        ∃ c, HasRes P (psi v P hP (s.1 j)) c := by
  subst hJ
  obtain ⟨ι₀, h⟩ := exists_fun (S := S) hLb hv hP hw h2 h3 hk hT hcard r hr
  exact ⟨ι₀, h, fun s j => exists_hasRes hP (s.1 j) (val_coord_le (S := S) hLb hP h3 s.2 j)⟩
end GlobalTheory.Mem.Col2.FunMv
