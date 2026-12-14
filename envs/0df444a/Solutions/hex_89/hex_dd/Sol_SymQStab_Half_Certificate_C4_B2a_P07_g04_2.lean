-- Prove2me | solution 2 for SymQStab.Half.Certificate.C4_B2a_P07_g04
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:45.025648+00:00
-- url     : https://prove2.me/submissions/e7e811de-5467-4022-aa3a-30e427e44d44

import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 500000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data
theorem solution :
    (evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 70183004 70183004) (.lf 79400329 81762132)) (.spT (.lf 69961133 69961133) (.lf 79167938 81452277))) (.spC (.spT (.lf 69747969 69747969) (.lf 79013463 81220791)) (.spT (.lf 69543342 69543342) (.lf 78782430 80912746)))) (.spC (.spC (.spT (.lf 69347094 69347094) (.lf 78629903 80683805)) (.spT (.lf 69159073 69159073) (.lf 78438122 80415313))) (.spC (.spT (.lf 68979134 68979134) (.lf 78246716 80147120)) (.spT (.lf 68807141 68807141) (.lf 78132208 79918105))))) (.spC (.spC (.spC (.spT (.lf 68642965 68642965) (.lf 77942983 79692340)) (.spT (.lf 68486485 68486485) (.lf 77828920 79464214))) (.spC (.spT (.lf 68337583 68337583) (.lf 77714857 79274146)) (.spT (.lf 68196152 68196152) (.lf 77563219 79084598)))) (.spC (.spC (.spT (.lf 68062089 68062089) (.lf 77449451 78857064)) (.spT (.lf 67935296 67935296) (.lf 77336055 78705869))) (.spC (.spT (.lf 67815684 67815684) (.lf 77260679 78479593)) (.spT (.lf 67703167 67703167) (.lf 77147615 78328840)))))) (.spC (.spC (.spC (.spC (.spT (.lf 67597665 67597665) (.lf 77077859 78185810)) (.spT (.lf 67499105 67499105) (.lf 77002625 78035340))) (.spC (.spT (.lf 67407417 67407417) (.lf 76927463 77885018)) (.spT (.lf 67322538 67322538) (.lf 76852376 77734842)))) (.spC (.spC (.spT (.lf 67244409 67244409) (.lf 76814996 77622540)) (.spT (.lf 67172977 67172977) (.lf 76777507 77510073))) (.spC (.spT (.lf 67108191 67108191) (.lf 76740037 77397679)) (.spT (.lf 67050009 67050009) (.lf 76702566 77285267))))) (.spC (.spC (.spC (.spT (.lf 66998390 66998390) (.lf 76665296 77210837)) (.spT (.lf 66953300 66953300) (.lf 76665296 77136005))) (.spC (.spT (.lf 66914707 66914707) (.lf 76627880 77023757)) (.spT (.lf 66882586 66882586) (.lf 76627880 76948925)))) (.spC (.spC (.spT (.lf 66856915 66856915) (.lf 76665260 76911564)) (.spT (.lf 66837677 66837677) (.lf 76665260 76836695))) (.spC (.spT (.lf 66824859 66824859) (.lf 76702712 76799225)) (.spT (.lf 66818452 66818452) (.lf 76702712 76761772))))))) = true) := by
  first | rfl | decide
