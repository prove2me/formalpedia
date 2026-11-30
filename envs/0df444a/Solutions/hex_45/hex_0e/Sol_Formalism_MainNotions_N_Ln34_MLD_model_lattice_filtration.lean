-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.MLD.model_lattice_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:01:09.980268+00:00
-- url     : https://prove2.me/submissions/b3ee189c-389c-4468-a0d6-37d39423e825

import Definitions.hex_5c.hex_5c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfC
import Definitions.hex_75.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfD
import Theorems.hex_0a.hex_05.Thm_Formalism_MainNotions_N_Ln34_MLD_eat_mem
import Theorems.hex_26.hex_49.Thm_Formalism_MainNotions_N_Ln34_MLD_filtration_value_local
import Theorems.hex_d5.hex_99.Thm_Formalism_MainNotions_N_Ln34_MLD_val_fil
import Theorems.hex_e5.hex_7c.Thm_Formalism_MainNotions_N_Ln34_MLD_lev_eat_zero
import Theorems.hex_2a.hex_a2.Thm_Formalism_MainNotions_N_Ln34_u3upPf_FilC_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MLD
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.N.Ln34.MLD
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (CA CB CK : ℝ) (hA : Adm1 D HW F Cm CA CB CK) (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) (K LL : FinExt l)
    (hG : Good K 1 LL) (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K)))
    (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL))
    (hr : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E) (h' : ℕ) (hh' : 1 ≤ h')
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (hT : IsCrys ((D.loc l).PD K) T.ρ)
    (hJ : ∀ τ, JumpsInV ((D.loc l).PD K) T.ρ τ (Set.Icc (-(h' : ℤ)) h'))
    (c : ZMod (finrank ℚ_[l] ↥(K0 K))) :
    (LinearMap.range (toLA ((HW l).W K 1 LL hG) T π' c ⊤)).map
        (smulLA ((HW l).W K 1 LL hG) T π' c (Formalism.MainNotions.DeltaInvariantLattices.Eat E π' ^ h')) ≤
      NL ((HW l).W K 1 LL hG) T (Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG) π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' c :=
  filtration_value_local ((HW l).W K 1 LL hG) T π' c (Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG) (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h'
    (eat_mem ((HW l).W K 1 LL hG) π' E hr.1)
    (fun τ ζ hpt => lev_eat_zero D HW K LL hG π' E hr c ζ τ hpt)
    (fun τ ζ hpt y hy => val_fil D HW F Cm hA.1 K LL hG T hT h' hJ π' c ζ τ hpt y hy)
    (fun τ a' a h => u3upPf_FilC_anti (PD := (D.loc l).PD K) T τ h)
end Formalism.MainNotions.N.Ln34.MLD
