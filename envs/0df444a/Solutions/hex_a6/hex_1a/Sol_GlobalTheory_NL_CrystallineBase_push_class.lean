-- Prove2me | solution 1 for GlobalTheory.NL.CrystallineBase.push_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:19:34.292119+00:00
-- url     : https://prove2.me/submissions/465d87d0-6e21-47df-870a-dda4e9f08488

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CrystallineBase
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 2000000
namespace GlobalTheory.NL.CrystallineBase
theorem _root_.solution {K K' LL : FinExt l} (hle : K.1 ≤ K'.1) (T : Lt K LL) (H : Subgroup ↥(GK K))
    (H' : Subgroup ↥(GK K')) (hm : ∀ g : ↥(GK K'), (⟨(g : GQ l), GK_le hle g.2⟩ : ↥(GK K)) ∈ H)
    (hm' : ∀ g : ↥H, ((g : ↥(GK K)) : GQ l) ∈ GK K') (htop : H' = ⊤)
    (cW cκ : ↥(latticeCocycles (resLat T H))) (c'' cκ' : ↥(latticeCocycles (resLat (resLt (K := K) (K' := K') (LL := LL) hle T) H')))
    (hW : ∀ g, (cW : ↥H → T.V) g = (c'' : ↥H' → (resLt (K := K) (K' := K') (LL := LL) hle T).V) (fMap H H' hm' htop g))
    (hκ : ∀ g, (cκ' : ↥H' → (resLt (K := K) (K' := K') (LL := LL) hle T).V) g = (cκ : ↥H → T.V) (eMap hle H H' hm g))
    (n : ℕ) (h : (Submodule.Quotient.mk c'' : LatticeCohomology (resLat (resLt (K := K) (K' := K') (LL := LL) hle T) H')) =
      n • Submodule.Quotient.mk cκ') :
    (Submodule.Quotient.mk cW : LatticeCohomology (resLat T H)) = n • Submodule.Quotient.mk cκ := by
  have e1 : (n • Submodule.Quotient.mk cκ' : LatticeCohomology (resLat (resLt (K := K) (K' := K') (LL := LL) hle T) H')) = Submodule.Quotient.mk (n • cκ') :=
    (map_nsmul (Submodule.mkQ _) n cκ').symm
  have e2 : (n • Submodule.Quotient.mk cκ : LatticeCohomology (resLat T H)) = Submodule.Quotient.mk (n • cκ) :=
    (map_nsmul (Submodule.mkQ _) n cκ).symm
  rw [e1] at h
  rw [e2]
  have h3 := (Submodule.Quotient.eq _).1 h
  apply (Submodule.Quotient.eq _).2
  rw [Submodule.mem_comap] at h3 ⊢
  obtain ⟨t, ht, hteq⟩ := h3
  refine ⟨t, ht, ?_⟩
  funext g
  have h1 := congrFun hteq (fMap H H' hm' htop g)
  have hW' : @id (resLt (K := K) (K' := K') (LL := LL) hle T).V ((cW : ↥H → T.V) g) = (c'' : ↥H' → (resLt (K := K) (K' := K') (LL := LL) hle T).V) (fMap H H' hm' htop g) := hW g
  have hκ'' : @id (resLt (K := K) (K' := K') (LL := LL) hle T).V ((cκ : ↥H → T.V) g) = (cκ' : ↥H' → (resLt (K := K) (K' := K') (LL := LL) hle T).V) (fMap H H' hm' htop g) :=
    (hκ (fMap H H' hm' htop g)).symm
  change (resLt (K := K) (K' := K') (LL := LL) hle T).ρ ((fMap H H' hm' htop g : ↥H') : ↥(GK K')) t - t =
    @id (resLt (K := K) (K' := K') (LL := LL) hle T).V ((cW : ↥H → T.V) g) - n • @id (resLt (K := K) (K' := K') (LL := LL) hle T).V ((cκ : ↥H → T.V) g)
  rw [hW', hκ'']
  exact h1
end GlobalTheory.NL.CrystallineBase
