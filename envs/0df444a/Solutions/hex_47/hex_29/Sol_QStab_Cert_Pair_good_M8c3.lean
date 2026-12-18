-- Prove2me | solution 1 for QStab.Cert.Pair.good_M8c3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T22:07:59.438087+00:00
-- url     : https://prove2.me/submissions/1079cbe9-94de-477c-8dae-ba83900dc98c

import Definitions.hex_96.hex_f2.Def_QStab_Cert_Pair_Data_M8c3_00
import Definitions.hex_45.hex_ac.Def_QStab_Cert_Pair_Data_M8c3_01
import Definitions.hex_18.hex_5e.Def_QStab_Cert_Pair_Data_M8c3_02
import Definitions.hex_a3.hex_f4.Def_QStab_Cert_Pair_Data_M8c3_03
import Definitions.hex_7a.hex_98.Def_QStab_Cert_Pair_LeafSound
import Definitions.hex_46.hex_52.Def_QStab_Stage2_Defs
import Definitions.hex_0b.hex_9d.Def_QStab_Stage2_PairReduction

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem solution : Good (evB3 (cqB 8)) (rootB3 8) := by
  have S := checkTree_sound (param_evB3 (cqB 8))
  exact (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves
    (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0000) (S _ _ Data.M8c3_0001)) (good_of_halves
    (a := 1) rfl (S _ _ Data.M8c3_0002) (S _ _ Data.M8c3_0003))) (good_of_halves (a := 0) rfl (good_of_halves
    (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0004) (S _ _ Data.M8c3_0005)) (S _ _
    Data.M8c3_0006)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0007) (S _ _
    Data.M8c3_0008)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0009) (S _ _ Data.M8c3_0010)))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c3_0011) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0012) (S _ _
    Data.M8c3_0013))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0014) (S _ _
    Data.M8c3_0015)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0016) (S _ _ Data.M8c3_0017))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c3_0018) (S _ _ Data.M8c3_0019)) (good_of_halves (a := 1) rfl (good_of_halves (a := 0) rfl (S _ _
    Data.M8c3_0020) (S _ _ Data.M8c3_0021)) (S _ _ Data.M8c3_0022))) (good_of_halves (a := 1) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0023) (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0024) (S
    _ _ Data.M8c3_0025))) (good_of_halves (a := 1) rfl (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0026) (S
    _ _ Data.M8c3_0027)) (S _ _ Data.M8c3_0028))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0029) (good_of_halves (a := 0)
    rfl (S _ _ Data.M8c3_0030) (S _ _ Data.M8c3_0031))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c3_0032) (S _ _ Data.M8c3_0033)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0034) (S
    _ _ Data.M8c3_0035)))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0036)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0037) (S _ _ Data.M8c3_0038))) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0039) (S _ _ Data.M8c3_0040)) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c3_0041) (S _ _ Data.M8c3_0042))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0043) (good_of_halves (a := 0) rfl (S _ _
    Data.M8c3_0044) (S _ _ Data.M8c3_0045))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c3_0046) (S _ _ Data.M8c3_0047)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0048) (S _ _
    Data.M8c3_0049)))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0050) (S _ _
    Data.M8c3_0051)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0052) (S _ _
    Data.M8c3_0053)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0054) (S _ _ Data.M8c3_0055))))))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a
    := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0056) (S _ _
    Data.M8c3_0057)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0058) (S _ _
    Data.M8c3_0059)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0060) (S _ _ Data.M8c3_0061))))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0062) (S _ _ Data.M8c3_0063))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0064) (S _ _ Data.M8c3_0065))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0066) (S _ _ Data.M8c3_0067))))) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0068) (S _ _
    Data.M8c3_0069)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0070) (S _ _
    Data.M8c3_0071)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0072) (S _ _ Data.M8c3_0073))))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0074) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c3_0075) (S _ _ Data.M8c3_0076)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0077) (S
    _ _ Data.M8c3_0078)))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a :=
    1) rfl (S _ _ Data.M8c3_0079) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c3_0080) (S _ _ Data.M8c3_0081)) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0082) (S _ _
    Data.M8c3_0083)))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0084) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0085) (S _ _ Data.M8c3_0086)) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c3_0087) (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0088) (S _ _ Data.M8c3_0089))))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0090) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0091) (good_of_halves (a := 0) rfl (S _ _
    Data.M8c3_0092) (S _ _ Data.M8c3_0093))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0094)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0095) (S _ _ Data.M8c3_0096))))) (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c3_0097) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M8c3_0098) (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0099) (S _ _ Data.M8c3_0100)))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0101) (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0102) (S
    _ _ Data.M8c3_0103)))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a :=
    0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0104) (good_of_halves (a := 0) rfl (good_of_halves (a
    := 1) rfl (S _ _ Data.M8c3_0105) (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0106) (S _ _
    Data.M8c3_0107))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0108) (good_of_halves (a := 0) rfl (S _ _
    Data.M8c3_0109) (S _ _ Data.M8c3_0110))))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0111)
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0112) (good_of_halves (a := 0)
    rfl (S _ _ Data.M8c3_0113) (S _ _ Data.M8c3_0114))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0115)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0116) (S _ _ Data.M8c3_0117)))))) (good_of_halves (a := 0)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0118) (good_of_halves (a := 0) rfl (good_of_halves (a :=
    1) rfl (S _ _ Data.M8c3_0119) (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0120) (S _ _ Data.M8c3_0121)))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0122) (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0123) (S
    _ _ Data.M8c3_0124))))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0125) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0126) (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0127) (S
    _ _ Data.M8c3_0128))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0129) (good_of_halves (a := 0) rfl (S
    _ _ Data.M8c3_0130) (S _ _ Data.M8c3_0131))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0132) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c3_0133) (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0134) (S _ _ Data.M8c3_0135)))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0136) (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0137) (S
    _ _ Data.M8c3_0138))))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0139) (good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0140) (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0141) (S
    _ _ Data.M8c3_0142))) (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0143) (good_of_halves (a := 0) rfl (S
    _ _ Data.M8c3_0144) (S _ _ Data.M8c3_0145)))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c3_0146) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0147)
    (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0148) (S _ _ Data.M8c3_0149))) (good_of_halves (a := 1) rfl
    (S _ _ Data.M8c3_0150) (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0151) (S _ _ Data.M8c3_0152)))))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0153) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
    rfl (S _ _ Data.M8c3_0154) (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0155) (S _ _ Data.M8c3_0156)))
    (good_of_halves (a := 1) rfl (S _ _ Data.M8c3_0157) (good_of_halves (a := 0) rfl (S _ _ Data.M8c3_0158) (S
    _ _ Data.M8c3_0159))))))))))
